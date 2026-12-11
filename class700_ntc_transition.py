"""Render a profile-driven NTC -> ETCS Level 2 DMI simulation as an MP4.

The profile JSON has the sections ``train``, ``aws``, ``transition`` and
``level2``.  ``level2`` may also contain:

    "acceleration_mps2": 0.7,                  # optional, default = train.ntc_acceleration_mps2
    "anticipate_speed_restrictions": true,     # optional, brake early for lower limits ahead
    "movement_authorities": [                  # optional; omitted = brake straight to 0
        {
            "id": "MA1",                       # optional label
            "issue_after_level2_entry_seconds": 0.0,
            "starts_at": "train",              # "train" (default) or "previous_ma_end"
            "length_m": 500,
            "speed_profile":    [{"length_m": 500, "speed_mph": 30}],
            "gradient_profile": [{"length_m": 500, "gradient": 2}]   # optional, + = uphill
        }
    ]

Each movement authority (MA) replaces the previous one ("train") or extends it
("previous_ma_end").  Distances in an MA are measured from the train's front at
the moment of issue ("train") or from the end of the previous MA.
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from copy import deepcopy
from dataclasses import dataclass
from pathlib import Path


MPH_TO_MPS = 0.44704
SVG_NS = "http://www.w3.org/2000/svg"

DIAL_MAX_MPH = 110.0
DIAL_SWEEP_DEGREES = 288.0

# Level 2 simulation.
SIM_STEP_SECONDS = 0.01
SIM_TIME_LIMIT_SECONDS = 3600.0

# Planning area geometry, measured from DMI.svg (SVG user units).
PA_Y_ZERO = 1466.394          # y of the 0 m line (the train's position)
PA_Y_TOP = 55.0               # top edge of the speed_scale panel
PA_MAX_DISTANCE_M = 4000.0    # top labelled distance
PA_LINEAR_LIMIT_M = 100.0     # linear below this, logarithmic above
# (distance m, y) control points of the logarithmic part.  The line at 100 m is
# unlabelled in the artwork; it was identified by fitting the log spacing.
PA_DISTANCE_POINTS = [
    (100.0, 1247.158),
    (500.0, 739.394),
    (2000.0, 303.158),
    (4000.0, 87.394),
]
PA_SPEED_LEFT = 2441.0        # left edge of the speed profile area
PA_SPEED_WIDTH = 526.0        # full width of the speed profile area ...
PA_MAX_SPEED_MPH = DIAL_MAX_MPH   # ... which represents this speed
PA_GRADIENT_X = 2275.0        # gradient column
PA_GRADIENT_WIDTH = 89.0
PA_MARKER_LINE_Y = 646.721826  # y of the tick line inside the marker templates

PSR_FILL = "rgb(45,82,115)"
GRADIENT_UP_FILL = "rgb(199,199,199)"
GRADIENT_DOWN_FILL = "rgb(90,90,91)"
GRADIENT_STROKE = "rgb(146,148,150)"
GRADIENT_FONT_SIZE = 58.75

# Example artwork in the SVG that is hidden and replaced by generated content.
PA_EXAMPLE_IDS = [
    "example_high_psr",
    "example_low_psr",
    "example_lower_psr",
    "decrease-in-psr",
    "decrease-in-psr1",
    "increase-in-psr",
    "example-negative-gradient-ma",
    "example-positive-gradient-ma",
]

# Speed arc ("speed_limit") and hook geometry, in the arc path's local
# coordinates, measured from DMI.svg.  The group carries
# matrix(1.095238, 0, 0, 1.095238, -35.714286, 4).
ARC_SCALE = 1.095238
ARC_TRANSLATE = (-35.714286, 4.0)
ARC_CENTRE = (932.079, 620.079)
ARC_OUTER_RADIUS = 620.079
ARC_INNER_RADIUS = 574.906
ARC_START_POINT = (600.851, 1144.279)       # 0 mph end of the arc
ARC_END_POINT_AT_55 = (952.88, 0.349)       # end of the arc as drawn (55 mph)
HOOK_TRANSLATE = (-1.0, 0.0)                # translate on the hook's own group
ARTWORK_SPEED_MPH = 55.0                    # speed the artwork is drawn for


# --------------------------------------------------------------------------
# SVG helpers
# --------------------------------------------------------------------------

def find_by_id(root: ET.Element, element_id: str) -> ET.Element:
    """Find an SVG element by its id, or raise a useful error."""
    for element in root.iter():
        if element.get("id") == element_id:
            return element
    raise KeyError(f"Could not find SVG element with id={element_id!r}")


def set_visible(root: ET.Element, element_id: str, visible: bool) -> None:
    """Set display on an SVG group without changing its other styling."""
    element = find_by_id(root, element_id)
    if visible:
        element.attrib.pop("display", None)
    else:
        element.set("display", "none")


def set_aws_state(root: ET.Element, active: bool) -> None:
    """Show the lit or unlit AWS sunflower depending on its active state."""
    set_visible(root, "aws-unlit", not active)
    set_visible(root, "aws-lit", active)


def set_speed_text(root: ET.Element, speed_mph: float) -> None:
    """Update the numeric speed readout inside the SVG's 'speed' group."""
    speed_group = find_by_id(root, "speed")
    text_elements = [
        element for element in speed_group.iter()
        if element.tag.rsplit("}", 1)[-1] == "text"
    ]
    if not text_elements:
        raise RuntimeError(
            "The SVG group 'speed' contains no text element for the speed readout."
        )
    text_elements[0].text = str(int(round(speed_mph)))


def set_needle(root: ET.Element, speed_mph: float, max_speed_mph: float = DIAL_MAX_MPH) -> None:
    """Rotate the needle around the centre of the speedometer."""
    needle = find_by_id(root, "needle")
    cx = 958.0
    cy = 676.0

    clamped_speed = max(0.0, min(max_speed_mph, speed_mph))
    angle_degrees = (
        (clamped_speed - max_speed_mph / 2.0)
        / max_speed_mph
    ) * DIAL_SWEEP_DEGREES
    angle = math.radians(angle_degrees)

    cos_a = math.cos(angle)
    sin_a = math.sin(angle)

    # Preserve the original needle group's translate(-4, 0).
    original_tx = -4.0
    tx = cx - cos_a * cx + sin_a * cy + cos_a * original_tx
    ty = cy - sin_a * cx - cos_a * cy + sin_a * original_tx

    needle.set(
        "transform",
        "matrix("
        f"{cos_a:.9f},{sin_a:.9f},{-sin_a:.9f},{cos_a:.9f},"
        f"{tx:.6f},{ty:.6f})"
    )


def _svg_element(parent: ET.Element, tag: str, attributes: dict) -> ET.Element:
    return ET.SubElement(parent, f"{{{SVG_NS}}}{tag}", attributes)


def _empty(element: ET.Element) -> None:
    """Remove all children of an element but keep its attributes."""
    for child in list(element):
        element.remove(child)


# --------------------------------------------------------------------------
# NTC / Level 2 mode switching
# --------------------------------------------------------------------------

def configure_ntc_start(root: ET.Element) -> None:
    """Put the supplied artwork into its initial NTC state."""
    set_visible(root, "ntc-and-l2", True)
    set_visible(root, "exclusively-ntc", True)
    set_visible(root, "exclusively-l2", False)
    set_visible(root, "rbc-connection", False)
    set_visible(root, "transition-ntc-to-l2", False)


def apply_transition_state(
    root: ET.Element,
    transition_elapsed: float,
    transition_lead: float,
    acknowledge_delay: float,
    acknowledge_duration: float,
    flash_interval: float,
) -> str:
    """Apply the NTC -> L2 sequence."""
    if transition_elapsed >= transition_lead:
        # Level 2 entry: swap the NTC-only elements for the L2-only ones.
        set_visible(root, "ntc-and-l2", True)
        set_visible(root, "exclusively-ntc", False)
        set_visible(root, "exclusively-l2", True)
        set_visible(root, "rbc-connection", False)
        set_visible(root, "transition-ntc-to-l2", False)
        return "L2"

    set_visible(root, "ntc-and-l2", True)
    set_visible(root, "exclusively-ntc", True)
    set_visible(root, "exclusively-l2", False)
    set_visible(root, "rbc-connection", True)
    set_visible(root, "transition-ntc-to-l2", True)

    if transition_elapsed < acknowledge_delay:
        set_visible(root, "l2-transition-announcement", True)
        set_visible(root, "l2-transition-acknowledge", False)
        return "NTC — transition announced"

    acknowledge_end = acknowledge_delay + acknowledge_duration
    if transition_elapsed < acknowledge_end:
        flash_phase = int(
            (transition_elapsed - acknowledge_delay) / flash_interval
        )
        acknowledge_visible = (flash_phase % 2 == 0)
        set_visible(root, "l2-transition-announcement", False)
        set_visible(root, "l2-transition-acknowledge", acknowledge_visible)
        return "NTC — transition acknowledgement flashing"

    set_visible(root, "l2-transition-announcement", True)
    set_visible(root, "l2-transition-acknowledge", False)
    return "NTC — acknowledgement assumed"


# --------------------------------------------------------------------------
# Movement authorities: data, parsing and validation
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class MovementAuthority:
    """One movement authority message, as written in the profile."""
    ma_id: str
    issue_time: float                 # seconds after Level 2 entry
    starts_at: str                    # "train" or "previous_ma_end"
    length_m: float
    speed_profile: tuple              # ((length_m, speed_mph), ...)
    gradient_profile: tuple           # ((length_m, gradient), ...)


@dataclass(frozen=True)
class Segment:
    """A stretch of track in metres from the Level 2 entry point."""
    start: float
    end: float
    value: float


@dataclass(frozen=True)
class ActiveAuthority:
    """The authority the train is currently working to."""
    ma_id: str
    speed: tuple                      # tuple[Segment, ...], value = mph
    gradient: tuple                   # tuple[Segment, ...], value = gradient
    end_of_authority: float


def _number(value, what: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{what} must be a number, got {value!r}.")
    value = float(value)
    if not math.isfinite(value):
        raise ValueError(f"{what} must be a finite number.")
    return value


def _check_speed(value: float, where: str) -> None:
    if value <= 0 or value > DIAL_MAX_MPH:
        raise ValueError(
            f"{where}: speed_mph must be greater than 0 and at most "
            f"{DIAL_MAX_MPH:g} mph, got {value:g}."
        )


def _no_check(value: float, where: str) -> None:
    return None


def _parse_profile(items, label: str, field_name: str, value_key: str, value_check):
    if not isinstance(items, list) or not items:
        raise ValueError(f"{label}: '{field_name}' must be a non-empty list.")
    parsed = []
    for position, item in enumerate(items, start=1):
        where = f"{label}: {field_name}[{position}]"
        if not isinstance(item, dict) or "length_m" not in item or value_key not in item:
            raise ValueError(
                f"{where} must be an object with 'length_m' and '{value_key}'."
            )
        length = _number(item["length_m"], f"{where} length_m")
        if length <= 0:
            raise ValueError(f"{where}: length_m must be greater than zero.")
        value = _number(item[value_key], f"{where} {value_key}")
        value_check(value, where)
        parsed.append((length, value))
    return tuple(parsed)


def parse_movement_authorities(level2: dict) -> list[MovementAuthority]:
    """Read and validate level2.movement_authorities."""
    raw = level2.get("movement_authorities", [])
    if not isinstance(raw, list):
        raise ValueError("level2.movement_authorities must be a list.")

    authorities: list[MovementAuthority] = []
    previous_issue_time = None
    for index, item in enumerate(raw, start=1):
        if not isinstance(item, dict):
            raise ValueError(f"movement_authorities[{index}] must be an object.")
        ma_id = str(item.get("id", f"MA{index}"))
        label = f"Movement authority {ma_id!r}"

        for key in ("issue_after_level2_entry_seconds", "length_m", "speed_profile"):
            if key not in item:
                raise ValueError(f"{label} is missing required field '{key}'.")

        issue_time = _number(
            item["issue_after_level2_entry_seconds"],
            f"{label}: issue_after_level2_entry_seconds",
        )
        if issue_time < 0:
            raise ValueError(f"{label}: issue time cannot be negative.")
        if previous_issue_time is not None and issue_time <= previous_issue_time:
            raise ValueError(
                f"{label}: issue times must be strictly increasing "
                f"({issue_time:g}s is not after {previous_issue_time:g}s)."
            )
        previous_issue_time = issue_time

        starts_at = item.get("starts_at", "train")
        if starts_at not in ("train", "previous_ma_end"):
            raise ValueError(
                f"{label}: starts_at must be 'train' or 'previous_ma_end', "
                f"got {starts_at!r}."
            )
        if starts_at == "previous_ma_end" and not authorities:
            raise ValueError(
                f"{label}: the first movement authority cannot start at "
                "'previous_ma_end'."
            )

        length_m = _number(item["length_m"], f"{label}: length_m")
        if length_m <= 0:
            raise ValueError(f"{label}: length_m must be greater than zero.")

        speed_profile = _parse_profile(
            item["speed_profile"], label, "speed_profile", "speed_mph", _check_speed
        )
        if "gradient_profile" in item:
            gradient_profile = _parse_profile(
                item["gradient_profile"], label, "gradient_profile",
                "gradient", _no_check,
            )
        else:
            gradient_profile = ()

        for field_name, profile in (
            ("speed_profile", speed_profile),
            ("gradient_profile", gradient_profile),
        ):
            if not profile:
                continue
            total = sum(length for length, _ in profile)
            if abs(total - length_m) > 1e-6 * max(1.0, length_m):
                raise ValueError(
                    f"{label}: {field_name} lengths add up to {total:g} m "
                    f"but length_m is {length_m:g} m."
                )

        authorities.append(
            MovementAuthority(
                ma_id=ma_id,
                issue_time=issue_time,
                starts_at=starts_at,
                length_m=length_m,
                speed_profile=speed_profile,
                gradient_profile=gradient_profile,
            )
        )
    return authorities


def _append_segments(target: list, start: float, profile: tuple) -> float:
    cursor = start
    for length, value in profile:
        target.append(Segment(cursor, cursor + length, value))
        cursor += length
    return cursor


def issue_authority(
    previous: ActiveAuthority | None,
    authority: MovementAuthority,
    train_position: float,
) -> ActiveAuthority:
    """Work out the active authority when a new MA is issued."""
    if authority.starts_at == "previous_ma_end" and previous is not None:
        start = previous.end_of_authority
        speed = [s for s in previous.speed if s.end > train_position]
        gradient = [g for g in previous.gradient if g.end > train_position]
    else:
        start = train_position
        speed = []
        gradient = []

    _append_segments(speed, start, authority.speed_profile)
    _append_segments(gradient, start, authority.gradient_profile)
    return ActiveAuthority(
        ma_id=authority.ma_id,
        speed=tuple(speed),
        gradient=tuple(gradient),
        end_of_authority=start + authority.length_m,
    )


def permitted_speed_mps(authority: ActiveAuthority | None, position: float) -> float:
    """Permitted speed at the train's position (0 with no authority)."""
    if authority is None or position >= authority.end_of_authority - 1e-9:
        return 0.0
    for segment in authority.speed:
        if segment.start - 1e-9 <= position < segment.end:
            return segment.value * MPH_TO_MPS
    return 0.0


# --------------------------------------------------------------------------
# Level 2 speed simulation
# --------------------------------------------------------------------------

class Level2Simulation:
    """Fixed-step simulation of the train after Level 2 entry.

    The train follows the permitted speed of the active movement authority:
    it brakes at ``deceleration_mps2`` when above it, accelerates at
    ``acceleration_mps2`` when below it, and stops at the end of authority.
    With ``anticipate`` it also brakes early for lower limits further ahead.
    Position is in metres from the Level 2 entry point.
    """

    def __init__(
        self,
        authorities: list[MovementAuthority],
        entry_speed_mph: float,
        acceleration_mps2: float,
        deceleration_mps2: float,
        anticipate: bool,
    ) -> None:
        self.authorities = authorities
        self.acceleration = acceleration_mps2
        self.deceleration = deceleration_mps2
        self.anticipate = anticipate

        self.positions: list[float] = []
        self.speeds: list[float] = []          # m/s
        self._issue_times: list[float] = []
        self._authorities: list[ActiveAuthority] = []
        self.duration = 0.0
        self._run(entry_speed_mph * MPH_TO_MPS)

    def _ceiling(self, authority: ActiveAuthority | None, position: float) -> float:
        """Highest speed (m/s) allowed at this position, incl. braking curves."""
        if authority is None:
            return 0.0
        ceiling = permitted_speed_mps(authority, position)
        distance_to_end = max(authority.end_of_authority - position, 0.0)
        ceiling = min(ceiling, math.sqrt(2.0 * self.deceleration * distance_to_end))
        if self.anticipate:
            for segment in authority.speed:
                if segment.start > position:
                    target = segment.value * MPH_TO_MPS
                    distance = segment.start - position
                    ceiling = min(
                        ceiling,
                        math.sqrt(target * target + 2.0 * self.deceleration * distance),
                    )
        return ceiling

    def braking_curve_speed_mph(
        self, authority: ActiveAuthority | None, position: float
    ) -> float:
        """Return the current speed ceiling, including active braking curves."""
        return self._ceiling(authority, position) / MPH_TO_MPS

    def braking_target_mph(
        self, authority: ActiveAuthority | None, position: float
    ) -> float:
        """Return the target speed responsible for the active braking curve.

        The target is the lower speed at the next restriction (or zero at the
        end of authority).  If no braking curve currently constrains the
        permitted speed, the current permitted speed is returned.
        """
        current_limit = permitted_speed_mps(authority, position)
        if authority is None or current_limit <= 0.0:
            return 0.0

        best_curve = current_limit
        best_target = current_limit

        # The end of the movement authority is a zero-speed target.
        distance_to_end = max(authority.end_of_authority - position, 0.0)
        end_curve = math.sqrt(2.0 * self.deceleration * distance_to_end)
        if end_curve < best_curve:
            best_curve = end_curve
            best_target = 0.0

        if self.anticipate:
            for segment in authority.speed:
                if segment.start <= position:
                    continue
                target = segment.value * MPH_TO_MPS
                if target >= current_limit:
                    continue
                distance = segment.start - position
                curve = math.sqrt(
                    target * target + 2.0 * self.deceleration * distance
                )
                if curve < best_curve:
                    best_curve = curve
                    best_target = target

        # Only colour a reduction when the braking curve is actually below
        # the current permitted speed.  Otherwise the normal grey arc remains.
        if best_curve >= current_limit - 1e-9:
            return current_limit / MPH_TO_MPS
        return best_target / MPH_TO_MPS

    def _run(self, entry_speed_mps: float) -> None:
        dt = SIM_STEP_SECONDS
        position = 0.0
        speed = entry_speed_mps
        authority: ActiveAuthority | None = None
        next_index = 0
        step = 0

        self.positions.append(position)
        self.speeds.append(speed)

        while True:
            elapsed = step * dt
            while (
                next_index < len(self.authorities)
                and self.authorities[next_index].issue_time <= elapsed + 1e-9
            ):
                authority = issue_authority(
                    authority, self.authorities[next_index], position
                )
                self._issue_times.append(elapsed)
                self._authorities.append(authority)
                next_index += 1

            ceiling = self._ceiling(authority, position)
            finished = (
                next_index >= len(self.authorities)
                and speed <= 1e-9
                and ceiling <= 1e-9
            )
            if finished:
                break
            if elapsed > SIM_TIME_LIMIT_SECONDS:
                raise RuntimeError(
                    "The Level 2 simulation did not finish within "
                    f"{SIM_TIME_LIMIT_SECONDS:g} simulated seconds."
                )

            previous_speed = speed
            if speed > ceiling:
                speed = max(ceiling, speed - self.deceleration * dt)
            elif speed < ceiling:
                speed = min(ceiling, speed + self.acceleration * dt)
            position += 0.5 * (previous_speed + speed) * dt

            if authority is not None and position >= authority.end_of_authority:
                position = authority.end_of_authority
                speed = 0.0

            step += 1
            self.positions.append(position)
            self.speeds.append(speed)

        self.duration = step * dt

    def state_at(self, elapsed: float):
        """Return (position_m, speed_mph, active authority) at a time."""
        index = min(max(int(elapsed / SIM_STEP_SECONDS + 1e-9), 0), len(self.positions) - 1)
        j = bisect.bisect_right(self._issue_times, elapsed + 1e-9) - 1
        authority = self._authorities[j] if j >= 0 else None
        return self.positions[index], self.speeds[index] / MPH_TO_MPS, authority


# --------------------------------------------------------------------------
# Planning area
# --------------------------------------------------------------------------

def distance_to_y(distance_m: float) -> float:
    """Map a distance ahead of the train to a y coordinate in the planning area."""
    if distance_m <= 0:
        return PA_Y_ZERO
    if distance_m > PA_MAX_DISTANCE_M:
        return PA_Y_TOP
    first_distance, first_y = PA_DISTANCE_POINTS[0]
    if distance_m <= first_distance:
        return PA_Y_ZERO + (first_y - PA_Y_ZERO) * distance_m / first_distance
    for (d1, y1), (d2, y2) in zip(PA_DISTANCE_POINTS, PA_DISTANCE_POINTS[1:]):
        if distance_m <= d2:
            fraction = (math.log(distance_m) - math.log(d1)) / (math.log(d2) - math.log(d1))
            return y1 + (y2 - y1) * fraction
    return PA_Y_TOP


class PlanningArea:
    """Replaces the planning area's example artwork with movement authority data."""

    def __init__(self, root: ET.Element) -> None:
        planning_area = find_by_id(root, "planning_area")

        # Copy the speed-change marker artwork before hiding the examples.
        self._decrease_template = self._make_template(root, "decrease-in-psr")
        self._increase_template = self._make_template(root, "increase-in-psr")
        for element_id in PA_EXAMPLE_IDS:
            set_visible(root, element_id, False)

        speed_scale = find_by_id(root, "speed_scale")
        position = list(planning_area).index(speed_scale) + 1
        # Speed areas sit above the dark panel but below the distance gridlines.
        self.speed_group = ET.Element(f"{{{SVG_NS}}}g", {"id": "ma-speed-profile"})
        planning_area.insert(position, self.speed_group)
        # Gradients and markers sit on top.
        self.overlay_group = _svg_element(
            planning_area, "g", {"id": "ma-gradients-and-markers"}
        )

    @staticmethod
    def _make_template(root: ET.Element, element_id: str) -> ET.Element:
        template = deepcopy(find_by_id(root, element_id))
        template.attrib.pop("id", None)
        template.attrib.pop("display", None)
        return template

    def update(self, authority: ActiveAuthority | None, train_position: float) -> None:
        _empty(self.speed_group)
        _empty(self.overlay_group)
        if authority is None:
            return

        # Permitted speed profile as stepped areas.
        for segment in authority.speed:
            near = max(segment.start - train_position, 0.0)
            far = segment.end - train_position
            if far <= 0 or near >= PA_MAX_DISTANCE_M:
                continue
            y_near = distance_to_y(near)
            y_far = distance_to_y(far)
            width = min(segment.value, PA_MAX_SPEED_MPH) / PA_MAX_SPEED_MPH * PA_SPEED_WIDTH
            _svg_element(self.speed_group, "rect", {
                "x": f"{PA_SPEED_LEFT:.3f}",
                "y": f"{y_far:.3f}",
                "width": f"{width:.3f}",
                "height": f"{max(y_near - y_far, 0.0):.3f}",
                "style": f"fill:{PSR_FILL};",
            })

        # Gradient column.
        for segment in authority.gradient:
            if segment.value == 0:
                continue
            near = max(segment.start - train_position, 0.0)
            far = segment.end - train_position
            if far <= 0 or near >= PA_MAX_DISTANCE_M:
                continue
            self._draw_gradient(distance_to_y(far), distance_to_y(near), segment.value)

        # Markers where the permitted speed changes.
        for before, after in zip(authority.speed, authority.speed[1:]):
            if abs(before.end - after.start) > 1e-6 or before.value == after.value:
                continue
            distance = before.end - train_position
            if not 0 < distance <= PA_MAX_DISTANCE_M:
                continue
            template = (
                self._decrease_template if after.value < before.value
                else self._increase_template
            )
            marker = deepcopy(template)
            offset = distance_to_y(distance) - PA_MARKER_LINE_Y
            marker.set("transform", f"matrix(1,0,0,1,0,{offset:.3f})")
            self.overlay_group.append(marker)

    def _draw_gradient(self, y_top: float, y_bottom: float, gradient: float) -> None:
        height = y_bottom - y_top
        if height <= 0:
            return
        fill = GRADIENT_UP_FILL if gradient > 0 else GRADIENT_DOWN_FILL
        _svg_element(self.overlay_group, "rect", {
            "x": f"{PA_GRADIENT_X:.3f}",
            "y": f"{y_top:.3f}",
            "width": f"{PA_GRADIENT_WIDTH:.3f}",
            "height": f"{height:.3f}",
            "style": f"fill:{fill};stroke:{GRADIENT_STROKE};stroke-width:4.89px;",
        })

        sign = "+" if gradient > 0 else "-"
        value = f"{abs(gradient):g}"
        centre_x = PA_GRADIENT_X + PA_GRADIENT_WIDTH / 2.0
        if height >= 160:
            self._gradient_text(centre_x, y_top + 47.0, sign)
            self._gradient_text(centre_x, y_bottom - 7.0, sign)
            self._gradient_text(centre_x, (y_top + y_bottom) / 2.0 + 21.0, value)
        elif height >= 70:
            self._gradient_text(centre_x, (y_top + y_bottom) / 2.0 + 21.0, value)

    def _gradient_text(self, x: float, y: float, content: str) -> None:
        text = _svg_element(self.overlay_group, "text", {
            "x": f"{x:.3f}",
            "y": f"{y:.3f}",
            "style": (
                "font-family:'ArialMT','Arial',sans-serif;"
                f"font-size:{GRADIENT_FONT_SIZE}px;"
                f"fill:{GRADIENT_STROKE};text-anchor:middle;"
            ),
        })
        text.text = content


# --------------------------------------------------------------------------
# Permitted speed arc and hook
# --------------------------------------------------------------------------

def _ring_angle(point: tuple) -> float:
    """Angle in degrees clockwise from 12 o'clock about the arc's centre."""
    return math.degrees(math.atan2(point[0] - ARC_CENTRE[0], ARC_CENTRE[1] - point[1]))


class SpeedHook:
    """Draw the permitted-speed arc and its yellow braking-curve section."""

    def __init__(self, root: ET.Element) -> None:
        arc_group = find_by_id(root, "speed_limit")
        self._arc_path = next(
            child for child in arc_group if child.tag.rsplit("}", 1)[-1] == "path"
        )
        self._yellow_path = ET.Element(
            f"{{{SVG_NS}}}path", {"style": "fill:rgb(255,204,0);"}
        )
        arc_group.insert(list(arc_group).index(self._arc_path) + 1, self._yellow_path)

        hook_parent = find_by_id(root, "speed_hook")
        self._hook_group = next(child for child in hook_parent if child.get("id") is None)

        self._start_angle = _ring_angle(ARC_START_POINT)
        self._end_angle_at_artwork_speed = _ring_angle(ARC_END_POINT_AT_55)
        self._hook_centre = (
            ARC_SCALE * ARC_CENTRE[0] + ARC_TRANSLATE[0],
            ARC_SCALE * ARC_CENTRE[1] + ARC_TRANSLATE[1],
        )

    @staticmethod
    def _polar(radius: float, angle_degrees: float) -> tuple:
        angle = math.radians(angle_degrees)
        return (
            ARC_CENTRE[0] + radius * math.sin(angle),
            ARC_CENTRE[1] - radius * math.cos(angle),
        )

    def _angle_for_speed(self, speed_mph: float) -> float:
        rotation = (speed_mph - ARTWORK_SPEED_MPH) / DIAL_MAX_MPH * DIAL_SWEEP_DEGREES
        return self._end_angle_at_artwork_speed + rotation

    def _sector_path(self, start_angle: float, end_angle: float) -> str:
        span = end_angle - start_angle
        if span <= 1e-9:
            return ""
        large = 1 if span > 180.0 else 0
        start_outer = self._polar(ARC_OUTER_RADIUS, start_angle)
        start_inner = self._polar(ARC_INNER_RADIUS, start_angle)
        end_outer = self._polar(ARC_OUTER_RADIUS, end_angle)
        end_inner = self._polar(ARC_INNER_RADIUS, end_angle)
        return (
            f"M{start_outer[0]:.3f},{start_outer[1]:.3f}"
            f"A{ARC_OUTER_RADIUS},{ARC_OUTER_RADIUS} 0 {large} 1 "
            f"{end_outer[0]:.3f},{end_outer[1]:.3f}"
            f"L{end_inner[0]:.3f},{end_inner[1]:.3f}"
            f"A{ARC_INNER_RADIUS},{ARC_INNER_RADIUS} 0 {large} 0 "
            f"{start_inner[0]:.3f},{start_inner[1]:.3f}Z"
        )

    def update(
        self, permitted_speed_mph: float, braking_target_mph: float | None = None
    ) -> None:
        speed = max(0.0, min(DIAL_MAX_MPH, permitted_speed_mph))
        target = speed if braking_target_mph is None else max(
            0.0, min(speed, braking_target_mph)
        )

        target_angle = self._angle_for_speed(target)
        end_angle = self._angle_for_speed(speed)

        # Grey remains up to the target speed.  Yellow fills only the section
        # between that target and the current braking-curve speed.
        self._arc_path.set("d", self._sector_path(self._start_angle, target_angle))
        self._yellow_path.set("d", self._sector_path(target_angle, end_angle))

        rotation = (speed - ARTWORK_SPEED_MPH) / DIAL_MAX_MPH * DIAL_SWEEP_DEGREES
        angle = math.radians(rotation)
        cos_a, sin_a = math.cos(angle), math.sin(angle)
        cx, cy = self._hook_centre
        tx, ty = HOOK_TRANSLATE
        e = cx - (cos_a * cx - sin_a * cy) + (cos_a * tx - sin_a * ty)
        f = cy - (sin_a * cx + cos_a * cy) + (sin_a * tx + cos_a * ty)
        self._hook_group.set(
            "transform",
            f"matrix({cos_a:.9f},{sin_a:.9f},{-sin_a:.9f},{cos_a:.9f},{e:.6f},{f:.6f})",
        )


# --------------------------------------------------------------------------
# Profile loading and rendering
# --------------------------------------------------------------------------

def load_profile(profile_path: Path) -> dict:
    profile_path = profile_path.expanduser().resolve()
    if not profile_path.is_file():
        raise FileNotFoundError(f"Profile JSON not found: {profile_path}")

    try:
        with profile_path.open("r", encoding="utf-8") as profile_file:
            config = json.load(profile_file)
    except json.JSONDecodeError as exc:
        raise ValueError(
            f"Invalid JSON in profile {profile_path}: {exc}"
        ) from exc

    required_sections = ["train", "aws", "transition", "level2"]
    for section in required_sections:
        if section not in config or not isinstance(config[section], dict):
            raise ValueError(
                f"The profile must contain a '{section}' object."
            )
    return config


def render_frame(
    root: ET.Element,
    output_path: Path,
    width: int,
    height: int,
) -> None:
    try:
        import cairosvg
    except ImportError as exc:
        raise RuntimeError(
            "CairoSVG is not installed. Run: python -m pip install cairosvg"
        ) from exc

    svg_bytes = ET.tostring(root, encoding="utf-8", xml_declaration=True)
    cairosvg.svg2png(
        bytestring=svg_bytes,
        write_to=str(output_path),
        output_width=width,
        output_height=height,
    )


def build_video(args: argparse.Namespace) -> None:
    config = load_profile(args.profile)

    train = config["train"]
    aws = config["aws"]
    transition = config["transition"]
    level2 = config["level2"]

    initial_speed = float(train.get("initial_speed_mph", 0.0))
    target_speed = float(train["target_speed_mph"])
    acceleration = float(train["ntc_acceleration_mps2"])
    aws_activate_at = float(aws["activate_at_seconds"])
    aws_deactivate_at = float(aws["deactivate_at_seconds"])
    transition_lead = float(
        transition["level2_entry_after_target_speed_seconds"]
    )
    acknowledge_delay = float(transition["acknowledge_delay_seconds"])
    acknowledge_duration = float(transition["acknowledge_duration_seconds"])
    flash_interval = float(transition["flash_interval_seconds"])
    deceleration = float(level2["deceleration_mps2"])
    l2_acceleration = float(level2.get("acceleration_mps2", acceleration))
    anticipate = bool(level2.get("anticipate_speed_restrictions", True))
    hold_at_zero = float(level2.get("hold_at_zero_seconds", 0.0))
    movement_authorities = parse_movement_authorities(level2)

    svg_path = args.svg.expanduser().resolve()
    if not svg_path.is_file():
        raise FileNotFoundError(f"SVG file not found: {svg_path}")

    ffmpeg = shutil.which("ffmpeg")
    if not ffmpeg:
        raise RuntimeError(
            "FFmpeg was not found on PATH. Install FFmpeg and try again."
        )

    try:
        import cairosvg  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "CairoSVG is not installed. Run: python -m pip install cairosvg"
        ) from exc

    tree = ET.parse(svg_path)
    root = tree.getroot()

    required_ids = [
        "ntc-and-l2",
        "exclusively-ntc",
        "exclusively-l2",
        "rbc-connection",
        "transition-ntc-to-l2",
        "l2-transition-announcement",
        "l2-transition-acknowledge",
        "needle",
        "speed",
        "aws-unlit",
        "aws-lit",
    ]
    if movement_authorities:
        required_ids += [
            "planning_area",
            "speed_scale",
            "speed_hook",
            "speed_limit",
            *PA_EXAMPLE_IDS,
        ]
    for element_id in required_ids:
        find_by_id(root, element_id)

    if initial_speed < 0 or target_speed <= initial_speed:
        raise ValueError("Target speed must be greater than a non-negative initial speed.")
    if acceleration <= 0:
        raise ValueError("NTC acceleration must be greater than zero.")
    if deceleration <= 0:
        raise ValueError("Level 2 deceleration must be greater than zero.")
    if l2_acceleration <= 0:
        raise ValueError("Level 2 acceleration must be greater than zero.")
    if args.fps <= 0 or args.width <= 0:
        raise ValueError("--fps and --width must be greater than zero.")
    if transition_lead <= 0:
        raise ValueError("Level 2 entry interval must be greater than zero.")
    if acknowledge_delay < 0 or acknowledge_duration <= 0:
        raise ValueError("Acknowledgement delay/duration must be valid.")
    if flash_interval <= 0:
        raise ValueError("Acknowledgement flash interval must be greater than zero.")
    if acknowledge_delay + acknowledge_duration > transition_lead:
        raise ValueError(
            "The acknowledgement sequence must finish before Level 2 entry."
        )
    if aws_activate_at < 0 or aws_deactivate_at < aws_activate_at:
        raise ValueError("AWS timings must be non-negative and deactivation cannot precede activation.")
    if hold_at_zero < 0:
        raise ValueError("The hold at zero speed cannot be negative.")

    view_box = root.get("viewBox")
    if not view_box:
        raise ValueError("The SVG needs a viewBox attribute.")
    view_values = [float(value) for value in view_box.replace(",", " ").split()]
    if len(view_values) != 4 or view_values[2] <= 0 or view_values[3] <= 0:
        raise ValueError(f"Invalid SVG viewBox: {view_box!r}")

    # H.264 yuv420p requires even width and height.
    width = args.width + (args.width % 2)
    height = int(round(width * view_values[3] / view_values[2]))
    height += height % 2

    ntc_acceleration_duration = (
        (target_speed - initial_speed) * MPH_TO_MPS / acceleration
    )
    level2_start_time = ntc_acceleration_duration + transition_lead

    simulation = None
    planning_area = None
    speed_hook = None
    if movement_authorities:
        simulation = Level2Simulation(
            movement_authorities,
            entry_speed_mph=target_speed,
            acceleration_mps2=l2_acceleration,
            deceleration_mps2=deceleration,
            anticipate=anticipate,
        )
        level2_duration = simulation.duration
        planning_area = PlanningArea(root)
        speed_hook = SpeedHook(root)
    else:
        level2_duration = target_speed * MPH_TO_MPS / deceleration

    total_duration = level2_start_time + level2_duration + hold_at_zero
    frame_count = int(math.ceil(total_duration * args.fps)) + 1

    output_path = args.output.expanduser().resolve()
    output_path.parent.mkdir(parents=True, exist_ok=True)

    if args.frames_dir:
        frames_dir = args.frames_dir.expanduser().resolve()
        frames_dir.mkdir(parents=True, exist_ok=True)
        for old_frame in frames_dir.glob("frame_*.png"):
            old_frame.unlink()
        temporary_frames = False
    else:
        temp_context = tempfile.TemporaryDirectory(prefix="class700_dmi_")
        frames_dir = Path(temp_context.name)
        temporary_frames = True

    configure_ntc_start(root)
    set_aws_state(root, False)

    profile_name = config.get("profile_name", args.profile.stem)
    print(f"Profile: {profile_name}")
    print(f"SVG: {svg_path}")
    print(f"Output: {output_path}")
    print(
        f"NTC acceleration: {initial_speed:g} to {target_speed:g} mph "
        f"at {acceleration:g} m/s² ({ntc_acceleration_duration:.2f}s)"
    )
    print(f"Level 2 entry: {level2_start_time:.2f}s into simulation")
    if simulation is None:
        print(
            f"Level 2 deceleration: {target_speed:g} to 0 mph "
            f"at {deceleration:g} m/s² ({level2_duration:.2f}s)"
        )
    else:
        print(
            f"Level 2: {len(movement_authorities)} movement authorities, "
            f"accelerate {l2_acceleration:g} / brake {deceleration:g} m/s², "
            f"look-ahead braking {'on' if anticipate else 'off'}"
        )
        for authority in movement_authorities:
            speeds = ", ".join(f"{s:g} mph x {l:g} m" for l, s in authority.speed_profile)
            print(
                f"  {authority.ma_id}: issued at L2 +{authority.issue_time:g}s "
                f"({level2_start_time + authority.issue_time:.2f}s), "
                f"{authority.length_m:g} m from {authority.starts_at}; {speeds}"
            )
        print(
            f"  Train stops {simulation.positions[-1]:.0f} m after Level 2 entry, "
            f"{simulation.duration:.2f}s in"
        )
    print(
        f"AWS: activates at {aws_activate_at:g}s, "
        f"deactivates at {aws_deactivate_at:g}s"
    )
    print(f"Rendering {frame_count} frames at {args.fps} fps ({width}x{height})...")

    try:
        for frame_index in range(frame_count):
            elapsed = min(frame_index / args.fps, total_duration)

            aws_active = aws_activate_at <= elapsed < aws_deactivate_at
            set_aws_state(root, aws_active)

            if elapsed < ntc_acceleration_duration:
                speed_mph = initial_speed + (
                    acceleration * elapsed / MPH_TO_MPS
                )
                speed_mph = min(target_speed, speed_mph)
                transition_elapsed = None
                phase = "NTC — accelerating"
                configure_ntc_start(root)

            else:
                transition_elapsed = elapsed - ntc_acceleration_duration

                if transition_elapsed < transition_lead:
                    speed_mph = target_speed
                    if transition_elapsed < 0.000001:
                        phase = "NTC — at target speed"
                    else:
                        phase = apply_transition_state(
                            root,
                            transition_elapsed,
                            transition_lead,
                            acknowledge_delay,
                            acknowledge_duration,
                            flash_interval,
                        )
                else:
                    # Enter Level 2.
                    phase = apply_transition_state(
                        root,
                        transition_elapsed,
                        transition_lead,
                        acknowledge_delay,
                        acknowledge_duration,
                        flash_interval,
                    )
                    level2_elapsed = transition_elapsed - transition_lead

                    if simulation is None:
                        # No movement authorities: constant-rate braking to a stop.
                        speed_mph = max(
                            0.0,
                            target_speed - (
                                deceleration * level2_elapsed / MPH_TO_MPS
                            ),
                        )
                        if speed_mph <= 0.0:
                            phase = "L2 — stopped"
                    else:
                        position, speed_mph, authority = simulation.state_at(
                            level2_elapsed
                        )
                        permitted_mph = (
                            permitted_speed_mps(authority, position) / MPH_TO_MPS
                        )
                        planning_area.update(authority, position)
                        braking_curve_mph = simulation.braking_curve_speed_mph(
                            authority, position
                        )
                        braking_target_mph = simulation.braking_target_mph(
                            authority, position
                        )
                        speed_hook.update(braking_curve_mph, braking_target_mph)
                        if authority is None:
                            phase = "L2 — no movement authority"
                        elif speed_mph <= 0.0:
                            phase = f"L2 — stopped ({authority.ma_id})"
                        else:
                            phase = (
                                f"L2 — {authority.ma_id}, {position:.0f} m, "
                                f"permitted {permitted_mph:.0f} mph"
                            )

            set_speed_text(root, speed_mph)
            set_needle(root, speed_mph)

            frame_path = frames_dir / f"frame_{frame_index:06d}.png"
            render_frame(root, frame_path, width, height)

            if frame_index % max(1, args.fps * 5) == 0:
                print(
                    f"  {elapsed:6.1f}s | {speed_mph:5.1f} mph | {phase}"
                )

        ffmpeg_command = [
            ffmpeg,
            "-hide_banner",
            "-loglevel", "warning",
            "-y",
            "-framerate", str(args.fps),
            "-i", str(frames_dir / "frame_%06d.png"),
            "-c:v", "libx264",
            "-preset", args.preset,
            "-crf", str(args.crf),
            "-pix_fmt", "yuv420p",
            "-movflags", "+faststart",
            str(output_path),
        ]
        print("Encoding MP4 with FFmpeg...")
        subprocess.run(ffmpeg_command, check=True)
        print(f"Finished: {output_path}")

    finally:
        if temporary_frames:
            temp_context.cleanup()
        elif args.frames_dir:
            print(f"PNG frames retained in: {frames_dir}")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Render a profile-driven NTC-to-Level-2 DMI simulation."
    )
    parser.add_argument(
        "svg",
        nargs="?",
        type=Path,
        default=Path("DMI.svg"),
        help="Input SVG (default: DMI.svg)",
    )
    parser.add_argument(
        "--profile",
        type=Path,
        default=Path("class700_profile.json"),
        help="Simulation profile JSON (default: class700_profile.json).",
    )
    parser.add_argument(
        "--output", type=Path, default=Path("ntc-to-l2.mp4"),
        help="Output MP4 filename.",
    )
    parser.add_argument("--fps", type=int, default=30,
                        help="Video frame rate (default: 30).")
    parser.add_argument("--width", type=int, default=1280,
                        help="Output width; height follows SVG aspect ratio.")
    parser.add_argument("--frames-dir", type=Path, default=None,
                        help="Optional directory in which to retain rendered PNG frames.")
    parser.add_argument("--preset", default="medium",
                        help="FFmpeg x264 preset (default: medium).")
    parser.add_argument("--crf", type=int, default=18,
                        help="FFmpeg quality value; lower is higher quality (default: 18).")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        build_video(args)
    except (FileNotFoundError, KeyError, RuntimeError, ValueError,
            ET.ParseError, subprocess.CalledProcessError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
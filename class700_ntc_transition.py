"""Render a profile-driven NTC -> ETCS Level 2 DMI simulation as an MP4.

The profile JSON contains global ``train`` and ``level2`` settings plus one
chronological ``events`` list. Every event time is measured from the start of
the complete simulation, not from Level 2 entry.

Supported event types: ``aws`` (activate/deactivate),
``transition_announcement``, ``transition_acknowledgement``, ``level2_entry``,
``engage_ato``, ``movement_authority`` and ``system_message``. Movement-authority
event data is held in its ``authority`` object.

A ``system_message`` event looks like::

    {"time_seconds": 29.2, "type": "system_message",
     "message": "Entered Level 2",          # required; long text wraps onto extra lines
     "duration_seconds": 10}                # optional; omitted = stays until scrolled off

The time shown beside the message is the event time, i.e. the time since the
start of the simulation, formatted MM:SS (H:MM:SS from one hour).

A movement authority may carry an optional ``"line_name"`` (inside its
``authority`` object).  The name is shown in the line name label while the train
is on the stretch of track that authority covers; with no ``line_name`` the label
is left blank.  Names that would run off the right of the screen are rejected.

Defensive driving in Level 2 (both optional ``level2`` settings, shown with
their defaults)::

    "eoa_margin_m": 20,                      # stop this far short of the end of
                                             # authority, unless at a station
    "station_departure_min_authority_m": 50  # a train that has stopped at a station
                                             # waits until at least this much
                                             # authority is ahead of it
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

# System message area (bottom left), measured from DMI_1.svg.  The message text
# is Arial Bold; the table gives its advance widths (1000 units = 1 em) for the
# printable ASCII characters 32..126, used to wrap long messages.
MESSAGE_LINE_PITCH = 87.0        # vertical distance between message lines
MESSAGE_MAX_LINES = 5            # lines that fit between the scroll arrows
MESSAGE_TEXT_X = 438.6           # left edge of the message text
MESSAGE_TEXT_RIGHT = 1456.0      # keep text clear of the scroll arrows (x = 1496)
MESSAGE_FONT_SIZE = 70.8
# Line name label (bottom right of the L2 display): Arial Regular, left aligned.
LINE_NAME_X = 2262.496            # text start (artwork x 2249.496 + group offset 13)
LINE_NAME_FONT_SIZE = 54.167
LINE_NAME_MAX_WIDTH = 2992.0 - LINE_NAME_X - 40.0   # keep clear of the screen edge
ARIAL_REGULAR_WIDTHS = (
    278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278,
    556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 278, 278, 584, 584, 584, 556,
    1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778,
    667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556,
    333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556,
    556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584,
)
ARIAL_BOLD_WIDTHS = (
    278, 333, 474, 556, 556, 889, 722, 238, 333, 333, 389, 584, 278, 333, 278, 278,
    556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 333, 333, 584, 584, 584, 611,
    975, 722, 722, 722, 722, 667, 611, 778, 722, 278, 556, 722, 611, 833, 722, 778,
    667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 333, 278, 333, 584, 556,
    333, 556, 611, 556, 611, 556, 333, 611, 611, 278, 278, 556, 278, 889, 611, 611,
    611, 611, 389, 556, 333, 611, 556, 778, 556, 556, 500, 389, 280, 389, 584,
)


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


def set_ato_state(root: ET.Element, active: bool, motion: str | None = None) -> None:
    """Display the ATO panel and its motoring/braking state."""
    set_visible(root, "das-forbidden", not active)
    set_visible(root, "ato", active)
    set_visible(root, "motoring", active and motion == "motoring")
    set_visible(root, "braking", active and motion == "braking")


def set_platform_countdown(root: ET.Element, seconds_remaining: float) -> None:
    """Update the numeric countdown in the FASDO platform indicator."""
    group = find_by_id(root, "platform_countdown")
    text_elements = [
        element for element in group.iter()
        if element.tag.rsplit("}", 1)[-1] == "text"
    ]
    if not text_elements:
        raise RuntimeError(
            "The SVG group 'platform_countdown' contains no text element."
        )
    text_element = text_elements[0]
    for child in list(text_element):
        text_element.remove(child)
    text_element.text = str(max(0, int(math.ceil(seconds_remaining - 1e-9))))


def set_fasdo_state(root: ET.Element, visible: bool, seconds_remaining: float = 0.0) -> None:
    """Show FASDO during a station dwell and update its countdown."""
    set_visible(root, "fasdo", visible)
    if visible:
        set_platform_countdown(root, seconds_remaining)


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
        # The radio block centre connection remains present throughout L2.
        set_visible(root, "rbc-connection", True)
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
    station_name: str | None
    station_offset_from_end_m: float | None
    station_dwell_time_seconds: float | None
    line_name: str | None = None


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
    stations: tuple                   # ((absolute_position_m, name, dwell_seconds), ...)
    lines: tuple = ()                 # ((start_m, end_m, line name or None), ...)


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


def parse_timeline(config: dict, level2_start_time: float) -> tuple[list[dict], list[MovementAuthority], dict]:
    """Validate the chronological event list and extract simulation events.

    Every event timestamp is measured from the start of the complete simulation.
    Movement-authority issue times are converted internally to Level 2-relative
    times because the train physics simulation begins at Level 2 entry.
    """
    raw = config.get("events")
    if not isinstance(raw, list) or not raw:
        raise ValueError("The profile must contain a non-empty 'events' list.")

    events = []
    previous_time = -1.0
    for index, item in enumerate(raw, start=1):
        if not isinstance(item, dict):
            raise ValueError(f"events[{index}] must be an object.")
        if "time_seconds" not in item or "type" not in item:
            raise ValueError(f"events[{index}] needs 'time_seconds' and 'type'.")
        event_time = _number(item["time_seconds"], f"events[{index}].time_seconds")
        if event_time < 0:
            raise ValueError(f"events[{index}].time_seconds cannot be negative.")
        if event_time < previous_time:
            raise ValueError("Events must be listed in chronological order.")
        previous_time = event_time
        events.append(dict(item, time_seconds=event_time))

    allowed = {"aws", "transition_announcement", "transition_acknowledgement", "level2_entry", "engage_ato", "movement_authority", "system_message"}
    for index, event in enumerate(events, start=1):
        if event["type"] not in allowed:
            raise ValueError(f"events[{index}]: unsupported event type {event['type']!r}.")

    l2_entries = [e for e in events if e["type"] == "level2_entry"]
    announcements = [e for e in events if e["type"] == "transition_announcement"]
    acknowledgements = [e for e in events if e["type"] == "transition_acknowledgement"]
    if len(l2_entries) != 1 or len(announcements) != 1 or len(acknowledgements) != 1:
        raise ValueError("Events must contain exactly one transition_announcement, transition_acknowledgement and level2_entry.")
    announcement = announcements[0]
    acknowledgement = acknowledgements[0]
    entry = l2_entries[0]
    ato_events = [e for e in events if e["type"] == "engage_ato"]
    if len(ato_events) > 1:
        raise ValueError("The profile can contain only one engage_ato event.")
    if ato_events and ato_events[0]["time_seconds"] < entry["time_seconds"]:
        raise ValueError("ATO can only be engaged at or after Level 2 entry.")
    if not announcement["time_seconds"] < acknowledgement["time_seconds"] < entry["time_seconds"]:
        raise ValueError("Transition events must be ordered: announcement, acknowledgement, then level2_entry.")
    ack_duration = _number(acknowledgement.get("duration_seconds", 2.0), "transition acknowledgement duration_seconds")
    flash_interval = _number(acknowledgement.get("flash_interval_seconds", 0.3), "transition acknowledgement flash_interval_seconds")
    if ack_duration <= 0 or flash_interval <= 0:
        raise ValueError("Acknowledgement duration and flash interval must be greater than zero.")
    if acknowledgement["time_seconds"] + ack_duration > entry["time_seconds"]:
        raise ValueError("The acknowledgement event must finish before Level 2 entry.")

    authorities = []
    for index, event in enumerate(events, start=1):
        if event["type"] != "movement_authority":
            continue
        payload = event.get("authority")
        if not isinstance(payload, dict):
            raise ValueError(f"events[{index}].authority must be an object.")
        authority_data = dict(payload)
        authority_data["issue_after_level2_entry_seconds"] = event["time_seconds"] - level2_start_time
        if authority_data["issue_after_level2_entry_seconds"] < -1e-9:
            raise ValueError(f"Movement authority {authority_data.get('id', index)!r} is issued before Level 2 entry.")
        authority_data["issue_after_level2_entry_seconds"] = max(0.0, authority_data["issue_after_level2_entry_seconds"])
        authorities.append(authority_data)

    # Reuse the established MA/profile validation after translating absolute times.
    authorities.sort(key=lambda item: item["issue_after_level2_entry_seconds"])
    level2 = {"movement_authorities": authorities}
    parsed_authorities = parse_movement_authorities_legacy(level2)
    return events, parsed_authorities, {
        "announcement_time": announcement["time_seconds"],
        "acknowledgement_time": acknowledgement["time_seconds"],
        "acknowledgement_duration": ack_duration,
        "flash_interval": flash_interval,
        "level2_entry_time": entry["time_seconds"],
    }


def line_name_text_width(text: str) -> float:
    """Approximate rendered width of text in the line name label font."""
    total = 0
    for character in text:
        code = ord(character)
        total += ARIAL_REGULAR_WIDTHS[code - 32] if 32 <= code <= 126 else 556
    return total * LINE_NAME_FONT_SIZE / 1000.0


def _parse_line_name(value, label: str) -> str | None:
    """Validate an optional line name; empty or missing means blank."""
    if value is None:
        return None
    if not isinstance(value, str):
        raise ValueError(f"{label}: line_name must be text, got {value!r}.")
    name = " ".join(value.split())
    if not name:
        return None
    if line_name_text_width(name) > LINE_NAME_MAX_WIDTH:
        raise ValueError(
            f"{label}: line_name {name!r} is too long for the label "
            f"(it must fit in about {int(LINE_NAME_MAX_WIDTH)} drawing units, "
            f"roughly 25 characters)."
        )
    return name


def parse_movement_authorities_legacy(level2: dict) -> list[MovementAuthority]:
    """Parse the internal MA representation used by the physics engine."""
    raw = level2.get("movement_authorities", [])
    if not isinstance(raw, list):
        raise ValueError("movement_authorities must be a list.")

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
        issue_time = _number(item["issue_after_level2_entry_seconds"], f"{label}: issue time")
        if issue_time < 0:
            raise ValueError(f"{label}: issue time cannot be negative.")
        if previous_issue_time is not None and issue_time <= previous_issue_time:
            raise ValueError(f"{label}: issue times must be strictly increasing.")
        previous_issue_time = issue_time
        starts_at = item.get("starts_at", "train")
        if starts_at not in ("train", "previous_ma_end"):
            raise ValueError(f"{label}: starts_at must be 'train' or 'previous_ma_end'.")
        if starts_at == "previous_ma_end" and not authorities:
            raise ValueError(f"{label}: first MA cannot start at previous_ma_end.")
        length_m = _number(item["length_m"], f"{label}: length_m")
        if length_m <= 0:
            raise ValueError(f"{label}: length_m must be greater than zero.")
        speed_profile = _parse_profile(item["speed_profile"], label, "speed_profile", "speed_mph", _check_speed)
        gradient_profile = _parse_profile(item["gradient_profile"], label, "gradient_profile", "gradient", _no_check) if "gradient_profile" in item else ()
        station_name = station_offset_from_end_m = station_dwell_time_seconds = None
        station = item.get("station")
        if station is not None:
            if not isinstance(station, dict):
                raise ValueError(f"{label}: station must be an object.")
            station_name = station.get("name")
            if not isinstance(station_name, str) or not station_name.strip():
                raise ValueError(f"{label}: station.name must be a non-empty string.")
            station_name = station_name.strip()
            if "offset_from_end_m" not in station:
                raise ValueError(f"{label}: station needs offset_from_end_m.")
            station_offset_from_end_m = _number(station["offset_from_end_m"], f"{label}: station.offset_from_end_m")
            if not 0 <= station_offset_from_end_m <= length_m:
                raise ValueError(f"{label}: station offset must be within the MA length.")
            station_dwell_time_seconds = _number(station.get("dwell_time_seconds", 10.0), f"{label}: station.dwell_time_seconds")
            if station_dwell_time_seconds < 0:
                raise ValueError(f"{label}: station dwell cannot be negative.")
        line_name = _parse_line_name(item.get("line_name"), label)
        for field_name, profile in (("speed_profile", speed_profile), ("gradient_profile", gradient_profile)):
            if profile:
                total = sum(length for length, _ in profile)
                if abs(total - length_m) > 1e-6 * max(1.0, length_m):
                    raise ValueError(f"{label}: {field_name} totals {total:g} m, expected {length_m:g} m.")
        authorities.append(MovementAuthority(ma_id, issue_time, starts_at, length_m, speed_profile, gradient_profile, station_name, station_offset_from_end_m, station_dwell_time_seconds, line_name))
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
        stations = [
            station for station in previous.stations if station[0] > train_position
        ]
        lines = [line for line in previous.lines if line[1] > train_position]
    else:
        start = train_position
        speed = []
        gradient = []
        stations = []
        lines = []

    _append_segments(speed, start, authority.speed_profile)
    _append_segments(gradient, start, authority.gradient_profile)
    lines.append((start, start + authority.length_m, authority.line_name))
    if authority.station_name is not None:
        station_position = (
            start + authority.length_m - authority.station_offset_from_end_m
        )
        stations.append((
            station_position,
            authority.station_name,
            authority.station_dwell_time_seconds or 0.0,
        ))
    return ActiveAuthority(
        ma_id=authority.ma_id,
        speed=tuple(speed),
        gradient=tuple(gradient),
        end_of_authority=start + authority.length_m,
        stations=tuple(stations),
        lines=tuple(lines),
    )


def permitted_speed_mps(authority: ActiveAuthority | None, position: float) -> float:
    """Permitted speed at the train's position (0 with no authority)."""
    if authority is None or position >= authority.end_of_authority - 1e-9:
        return 0.0
    for segment in authority.speed:
        if segment.start - 1e-9 <= position < segment.end:
            return segment.value * MPH_TO_MPS
    return 0.0


def line_name_at(authority: ActiveAuthority | None, position: float) -> str:
    """Line name for the stretch of track the train is on ("" = blank)."""
    if authority is None or not authority.lines:
        return ""
    for start, end, name in authority.lines:
        if start - 1e-9 <= position < end:
            return name or ""
    # Standing exactly at the end of the last stretch still belongs to it.
    start, end, name = authority.lines[-1]
    if end - 1e-9 <= position <= end + 1e-6:
        return name or ""
    return ""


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
        eoa_margin_m: float = 20.0,
        min_departure_authority_m: float = 50.0,
    ) -> None:
        self.authorities = authorities
        self.acceleration = acceleration_mps2
        self.deceleration = deceleration_mps2
        self.anticipate = anticipate
        self.eoa_margin = eoa_margin_m
        self.min_departure_authority = min_departure_authority_m

        self.positions: list[float] = []
        self.speeds: list[float] = []          # m/s
        self._issue_times: list[float] = []
        self._authorities: list[ActiveAuthority] = []
        self.duration = 0.0
        self.station_dwells: list[tuple[float, float, str]] = []
        # (start, end, station name): time spent waiting at a station after the
        # dwell because too little authority was ahead.  Seconds after L2 entry.
        self.departure_holds: list[tuple[float, float, str]] = []
        self._run(entry_speed_mph * MPH_TO_MPS)

    def _stop_position(self, authority: ActiveAuthority) -> float:
        """Where the train must come to a stop for the end of authority.

        This is ``eoa_margin`` short of the end of authority.  A station inside
        that margin is a legitimate stopping point, so the train may go as far
        as the last such station.
        """
        stop = authority.end_of_authority - self.eoa_margin
        for station_position, _station_name, _dwell_seconds in authority.stations:
            if station_position > stop:
                stop = station_position
        return stop

    def _base_ceiling(self, authority: ActiveAuthority | None, position: float) -> float:
        """Permissible-speed ceiling, including EoA and future speed restrictions."""
        if authority is None:
            return 0.0
        ceiling = permitted_speed_mps(authority, position)
        distance_to_end = max(self._stop_position(authority) - position, 0.0)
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

    def _ceiling(self, authority: ActiveAuthority | None, position: float) -> float:
        """Actual speed ceiling, including station stopping targets."""
        ceiling = self._base_ceiling(authority, position)
        if authority is None:
            return ceiling
        for station_position, _station_name, _dwell_seconds in authority.stations:
            distance = station_position - position
            # Once the train has reached the station, it has passed that
            # stopping target; it must be free to accelerate away again.
            if distance > 1e-6:
                station_ceiling = math.sqrt(
                    2.0 * self.deceleration * max(distance, 0.0)
                )
                ceiling = min(ceiling, station_ceiling)
        return ceiling

    def braking_curve_speed_mph(
        self, authority: ActiveAuthority | None, position: float
    ) -> float:
        """Return the generic braking curve, excluding station-specific stops."""
        return self._base_ceiling(authority, position) / MPH_TO_MPS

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
        distance_to_end = max(self._stop_position(authority) - position, 0.0)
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

    def braking_indication(
        self,
        authority: ActiveAuthority | None,
        position: float,
        speed_mph: float,
    ) -> tuple[float | None, float | None]:
        """Return (braking curve, target) in mph for the yellow arc section.

        A braking curve is only worth showing when braking is actually needed,
        i.e. the train is travelling faster than the target speed.  A train
        that is standing, or already slower than the target (for example just
        after a station stop with a lower limit ahead), is not required to
        brake, so (None, None) is returned and no yellow section is drawn.
        """
        target = self.braking_target_mph(authority, position)
        if speed_mph <= target + 1e-3:
            return None, None
        return self.braking_curve_speed_mph(authority, position), target

    def station_braking_curve_mph(
        self, authority: ActiveAuthority | None, position: float
    ) -> float | None:
        """Return the braking speed for the nearest upcoming station stop.

        A station is treated as a zero-speed target.  The nearest upcoming
        station produces the most restrictive of the station stopping curves.
        Return None when there is no upcoming station or when the station
        curve does not constrain the existing permissible-speed ceiling.
        """
        if authority is None or not authority.stations:
            return None

        upcoming_distances = [
            station_position - position
            for station_position, _station_name, _dwell_seconds in authority.stations
            if station_position > position + 1e-9
        ]
        if not upcoming_distances:
            return None

        distance = min(upcoming_distances)
        station_curve_mps = math.sqrt(2.0 * self.deceleration * distance)
        existing_ceiling_mps = self._base_ceiling(authority, position)
        if station_curve_mps > existing_ceiling_mps + 1e-9:
            return None
        return station_curve_mps / MPH_TO_MPS

    def _run(self, entry_speed_mps: float) -> None:
        dt = SIM_STEP_SECONDS
        position = 0.0
        speed = entry_speed_mps
        authority: ActiveAuthority | None = None
        next_index = 0
        step = 0
        dwell_remaining = 0.0
        # Set when the train stops at a station; cleared once it is allowed to leave.
        held_station: tuple[float, str] | None = None
        hold_started: float | None = None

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

            # A station dwell advances simulation time without advancing the
            # train. Once it expires, normal acceleration resumes.
            if dwell_remaining > 1e-9:
                speed = 0.0
                dwell_remaining = max(0.0, dwell_remaining - dt)
                step += 1
                self.positions.append(position)
                self.speeds.append(speed)
                continue

            ceiling = self._ceiling(authority, position)

            # Defensive departure: a train standing at a station only sets off
            # once enough authority is ahead of it.
            if held_station is not None:
                available = (
                    authority.end_of_authority - position if authority is not None else 0.0
                )
                if available < self.min_departure_authority - 1e-9:
                    ceiling = 0.0
                    if hold_started is None:
                        hold_started = elapsed
                else:
                    if hold_started is not None:
                        self.departure_holds.append((hold_started, elapsed, held_station[1]))
                    held_station = None
                    hold_started = None

            finished = (
                next_index >= len(self.authorities)
                and speed <= 1e-9
                and ceiling <= 1e-9
            )
            if finished:
                if hold_started is not None:
                    self.departure_holds.append((hold_started, elapsed, held_station[1]))
                break
            if elapsed > SIM_TIME_LIMIT_SECONDS:
                raise RuntimeError(
                    "The Level 2 simulation did not finish within "
                    f"{SIM_TIME_LIMIT_SECONDS:g} simulated seconds."
                )

            previous_speed = speed
            previous_position = position
            if speed > ceiling:
                speed = max(ceiling, speed - self.deceleration * dt)
            elif speed < ceiling:
                speed = min(ceiling, speed + self.acceleration * dt)
            position += 0.5 * (previous_speed + speed) * dt

            # Snap the final integration step to the station, stop exactly,
            # and begin the configured dwell. The station is then behind the
            # train, so _ceiling no longer constrains acceleration away.
            reached_station = None
            if authority is not None:
                reached_station = next(
                    (
                        (station_position, station_name, dwell_seconds)
                        for station_position, station_name, dwell_seconds
                        in authority.stations
                        if previous_position < station_position <= position + 1e-9
                    ),
                    None,
                )
                if reached_station is not None:
                    station_position, station_name, dwell_seconds = reached_station
                    position = station_position
                    dwell_remaining = dwell_seconds
                    speed = 0.0
                    held_station = (station_position, station_name)
                    hold_started = None
                    if dwell_seconds > 0:
                        dwell_start = (step + 1) * dt
                        self.station_dwells.append((
                            dwell_start,
                            dwell_start + dwell_seconds,
                            station_name,
                        ))

            # Stop exactly at the stopping point short of the end of authority
            # (only when crossing it; never pull the train backwards).
            if authority is not None and reached_station is None:
                stop_position = self._stop_position(authority)
                if previous_position < stop_position <= position + 1e-9:
                    position = stop_position
                    speed = 0.0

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

    def motion_state_at(self, elapsed: float) -> str | None:
        """Return the train's actual motion trend: motoring, braking or None."""
        index = min(max(int(elapsed / SIM_STEP_SECONDS + 1e-9), 0), len(self.speeds) - 1)
        if index == 0 or self.speeds[index] <= 1e-9:
            return None                      # standing still: neither M nor B
        change = self.speeds[index] - self.speeds[index - 1]
        if change > 1e-8:
            return "motoring"
        if change < -1e-8:
            return "braking"
        return None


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

        # The end of authority is itself a reduction to a 0 mph target.
        # It has no following speed-profile segment, so add its decrease
        # marker explicitly rather than relying on the change-marker loop.
        eoa_distance = authority.end_of_authority - train_position
        if 0 < eoa_distance <= PA_MAX_DISTANCE_M:
            marker = deepcopy(self._decrease_template)
            offset = distance_to_y(eoa_distance) - PA_MARKER_LINE_Y
            marker.set("transform", f"matrix(1,0,0,1,0,{offset:.3f})")
            self.overlay_group.append(marker)

    def _draw_gradient(self, y_top: float, y_bottom: float, gradient: float) -> None:
        height = y_bottom - y_top
        if height <= 0:
            return
        fill = GRADIENT_UP_FILL if gradient >= 0 else GRADIENT_DOWN_FILL
        _svg_element(self.overlay_group, "rect", {
            "x": f"{PA_GRADIENT_X:.3f}",
            "y": f"{y_top:.3f}",
            "width": f"{PA_GRADIENT_WIDTH:.3f}",
            "height": f"{height:.3f}",
            "style": f"fill:{fill};stroke:{GRADIENT_STROKE};stroke-width:4.89px;",
        })

        sign = "+" if gradient >= 0 else "-"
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
        self._white_path = ET.Element(
            f"{{{SVG_NS}}}path", {"style": "fill:#ffffff;"}
        )
        arc_group.insert(list(arc_group).index(self._arc_path) + 1, self._yellow_path)
        arc_group.insert(list(arc_group).index(self._yellow_path) + 1, self._white_path)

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
        self,
        permitted_speed_mph: float,
        braking_curve_speed_mph: float | None = None,
        braking_target_mph: float | None = None,
        station_braking_mph: float | None = None,
    ) -> None:
        permitted = max(0.0, min(DIAL_MAX_MPH, permitted_speed_mph))
        curve = permitted if braking_curve_speed_mph is None else max(
            0.0, min(permitted, braking_curve_speed_mph)
        )
        target = curve if braking_target_mph is None else max(
            0.0, min(curve, braking_target_mph)
        )

        permitted_angle = self._angle_for_speed(permitted)
        curve_angle = self._angle_for_speed(curve)
        target_angle = self._angle_for_speed(target)

        # The grey arc always represents the actual permissible speed limit.
        # The yellow section overlays it between the target restriction and
        # the current generic braking curve.
        self._arc_path.set(
            "d", self._sector_path(self._start_angle, permitted_angle)
        )
        if curve < permitted - 1e-6 and curve > target + 1e-6:
            self._yellow_path.set(
                "d", self._sector_path(target_angle, curve_angle)
            )
        else:
            self._yellow_path.set("d", "")

        # A station stop is shown as a white braking-curve sector.  It is
        # deliberately drawn last so it overlays the normal speed arc.
        if station_braking_mph is not None:
            station_speed = max(0.0, min(permitted, station_braking_mph))
            station_angle = self._angle_for_speed(station_speed)
            self._white_path.set(
                "d", self._sector_path(self._start_angle, station_angle)
            )
        else:
            self._white_path.set("d", "")

        rotation = (permitted - ARTWORK_SPEED_MPH) / DIAL_MAX_MPH * DIAL_SWEEP_DEGREES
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
# System messages
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class SystemMessage:
    """A message sent to the driver at a given time since the simulation start."""
    time: float
    text: str
    lines: tuple                      # text wrapped to the width of the message area
    end_time: float | None            # None = stays until scrolled off


def message_text_width(text: str) -> float:
    """Approximate rendered width of text in the message font."""
    total = 0
    for character in text:
        code = ord(character)
        total += ARIAL_BOLD_WIDTHS[code - 32] if 32 <= code <= 126 else 556
    return total * MESSAGE_FONT_SIZE / 1000.0


def wrap_message(text: str, max_width: float, where: str) -> list[str]:
    """Break a message into lines that fit the message area."""
    lines: list[str] = []
    current = ""
    for word in text.split():
        if message_text_width(word) > max_width:
            raise ValueError(f"{where}: the word {word!r} is too long for the message area.")
        candidate = word if not current else f"{current} {word}"
        if message_text_width(candidate) <= max_width:
            current = candidate
        else:
            lines.append(current)
            current = word
    lines.append(current)
    return lines


def format_message_time(seconds: float) -> str:
    """Time since simulation start as MM:SS (H:MM:SS from one hour)."""
    total = int(math.floor(seconds + 1e-9))
    hours, remainder = divmod(total, 3600)
    minutes, secs = divmod(remainder, 60)
    if hours:
        return f"{hours}:{minutes:02d}:{secs:02d}"
    return f"{minutes:02d}:{secs:02d}"


def parse_system_messages(events: list[dict]) -> list[SystemMessage]:
    """Extract and validate the system_message events."""
    messages = []
    for index, event in enumerate(events, start=1):
        if event["type"] != "system_message":
            continue
        where = f"events[{index}] (system_message)"
        text = event.get("message")
        if not isinstance(text, str) or not text.strip():
            raise ValueError(f"{where}: 'message' must be a non-empty string.")
        text = " ".join(text.split())
        lines = wrap_message(text, MESSAGE_TEXT_RIGHT - MESSAGE_TEXT_X, where)
        end_time = None
        if event.get("duration_seconds") is not None:
            duration = _number(event["duration_seconds"], f"{where}: duration_seconds")
            if duration <= 0:
                raise ValueError(f"{where}: duration_seconds must be greater than zero.")
            end_time = event["time_seconds"] + duration
        messages.append(SystemMessage(event["time_seconds"], text, tuple(lines), end_time))
    return messages


def _set_text(group: ET.Element, content: str) -> None:
    """Replace the text in the first text element of a group."""
    text_element = next(
        element for element in group.iter()
        if element.tag.rsplit("}", 1)[-1] == "text"
    )
    for child in list(text_element):
        text_element.remove(child)
    text_element.text = content


class SystemMessages:
    """Shows system_message events in the message area.

    Oldest messages are at the top and the newest at the bottom.  When more
    lines are current than fit, the oldest lines scroll off the top.
    """

    def __init__(self, root: ET.Element, messages: list[SystemMessage]) -> None:
        self.messages = messages
        area = find_by_id(root, "system_messages")

        self._template = deepcopy(find_by_id(root, "example_message"))
        children = list(self._template)
        self._time_index = next(i for i, c in enumerate(children) if c.get("id") == "time")
        self._content_index = next(i for i, c in enumerate(children) if c.get("id") == "content")
        for element in self._template.iter():
            element.attrib.pop("id", None)
        # The artwork's placeholder message is never shown.
        set_visible(root, "example_message", False)

        self._lines_group = _svg_element(area, "g", {"id": "system-message-lines"})
        self._shown = None

    def _current_lines(self, elapsed: float) -> tuple:
        lines = []
        for message in self.messages:
            if message.time > elapsed + 1e-9:
                break
            if message.end_time is not None and elapsed >= message.end_time - 1e-9:
                continue
            stamp = format_message_time(message.time)
            for position, text in enumerate(message.lines):
                lines.append((stamp if position == 0 else None, text))
        return tuple(lines[-MESSAGE_MAX_LINES:])

    def update(self, elapsed: float) -> None:
        lines = self._current_lines(elapsed)
        if lines == self._shown:
            return
        self._shown = lines
        _empty(self._lines_group)
        for row, (stamp, text) in enumerate(lines):
            line = deepcopy(self._template)
            line.set("transform", f"matrix(1,0,0,1,0,{row * MESSAGE_LINE_PITCH:.3f})")
            parts = list(line)
            _set_text(parts[self._content_index], text)
            if stamp is None:
                line.remove(parts[self._time_index])
            else:
                _set_text(parts[self._time_index], stamp)
            self._lines_group.append(line)


class LineNameLabel:
    """The line name label of the Level 2 display."""

    def __init__(self, root: ET.Element) -> None:
        group = find_by_id(root, "line_name")
        self._text = next(
            element for element in group.iter()
            if element.tag.rsplit("}", 1)[-1] == "text"
        )
        self._shown = None

    def update(self, name: str) -> None:
        if name == self._shown:
            return
        self._shown = name
        for child in list(self._text):
            self._text.remove(child)
        self._text.text = name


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

    if not isinstance(config, dict):
        raise ValueError("The profile root must be a JSON object.")
    if "train" not in config or not isinstance(config["train"], dict):
        raise ValueError("The profile must contain a 'train' object.")
    if "level2" not in config or not isinstance(config["level2"], dict):
        raise ValueError("The profile must contain a 'level2' object.")
    if "events" not in config or not isinstance(config["events"], list):
        raise ValueError("The profile must contain an 'events' list.")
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
    level2 = config.get("level2", {})
    if not isinstance(level2, dict):
        raise ValueError("'level2' must be an object.")

    initial_speed = float(train.get("initial_speed_mph", 0.0))
    target_speed = float(train["target_speed_mph"])
    acceleration = float(train["ntc_acceleration_mps2"])
    deceleration = float(level2["deceleration_mps2"])
    l2_acceleration = float(level2.get("acceleration_mps2", acceleration))
    anticipate = bool(level2.get("anticipate_speed_restrictions", True))
    hold_at_zero = float(level2.get("hold_at_zero_seconds", 0.0))
    eoa_margin = float(level2.get("eoa_margin_m", 20.0))
    min_departure_authority = float(level2.get("station_departure_min_authority_m", 50.0))
    ntc_acceleration_duration = (target_speed - initial_speed) * MPH_TO_MPS / acceleration
    # Parse event times once the Level 2 entry event is known.
    events, movement_authorities, transition_events = parse_timeline(config, 0.0)
    level2_start_time = transition_events["level2_entry_time"]
    events, movement_authorities, transition_events = parse_timeline(config, level2_start_time)
    announcement_time = transition_events["announcement_time"]
    acknowledge_time = transition_events["acknowledgement_time"]
    acknowledge_duration = transition_events["acknowledgement_duration"]
    flash_interval = transition_events["flash_interval"]
    transition_lead = level2_start_time - announcement_time
    acknowledge_delay = acknowledge_time - announcement_time
    if announcement_time < ntc_acceleration_duration - 1e-4:
        raise ValueError("The transition_announcement event cannot occur before the train reaches target speed.")
    aws_events = [e for e in events if e["type"] == "aws"]
    ato_events = [e for e in events if e["type"] == "engage_ato"]
    aws_state_events = []
    for event in aws_events:
        action = event.get("action")
        if action not in ("activate", "deactivate"):
            raise ValueError("AWS events need action 'activate' or 'deactivate'.")
        aws_state_events.append((event["time_seconds"], action == "activate"))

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
        "das-forbidden",
        "ato",
        "motoring",
        "braking",
        "fasdo",
        "platform_countdown",
        "line_name",
        "system_messages",
        "example_message",
        "time",
        "content",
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
    if level2_start_time <= ntc_acceleration_duration:
        raise ValueError("Level 2 entry must occur after the train reaches target speed.")
    if eoa_margin < 0:
        raise ValueError("level2.eoa_margin_m cannot be negative.")
    if min_departure_authority < 0:
        raise ValueError("level2.station_departure_min_authority_m cannot be negative.")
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
            eoa_margin_m=eoa_margin,
            min_departure_authority_m=min_departure_authority,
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
    set_ato_state(root, False)
    set_fasdo_state(root, False)
    system_messages = parse_system_messages(events)
    message_display = SystemMessages(root, system_messages)
    line_label = LineNameLabel(root)
    line_label.update("")            # blank unless a movement authority names the line
    aws_active = False
    aws_event_index = 0
    ato_active = False
    ato_event_index = 0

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
        print(
            f"  Defensive driving: stop {eoa_margin:g} m short of the end of authority "
            f"(unless at a station); leave a station only with "
            f">= {min_departure_authority:g} m of authority ahead"
        )
        for authority in movement_authorities:
            speeds = ", ".join(f"{s:g} mph x {l:g} m" for l, s in authority.speed_profile)
            print(
                f"  {authority.ma_id}: issued at L2 +{authority.issue_time:g}s "
                f"({level2_start_time + authority.issue_time:.2f}s), "
                f"{authority.length_m:g} m from {authority.starts_at}; {speeds}"
                + (f"; line {authority.line_name!r}" if authority.line_name else "")
            )
            if authority.station_name is not None:
                print(
                    f"    Station {authority.station_name!r}: "
                    f"{authority.station_offset_from_end_m:g} m before MA end; "
                    f"dwell {authority.station_dwell_time_seconds:g} s"
                )
        for hold_start, hold_end, hold_station in simulation.departure_holds:
            if hold_end - hold_start < 0.05:
                print(
                    f"  Held at {hold_station!r} from {level2_start_time + hold_start:.1f}s "
                    f"to the end of the simulation: never given "
                    f"{min_departure_authority:g} m of authority"
                )
            else:
                print(
                    f"  Held at {hold_station!r} for {hold_end - hold_start:.1f}s "
                    f"({level2_start_time + hold_start:.1f}s to "
                    f"{level2_start_time + hold_end:.1f}s) waiting for "
                    f"{min_departure_authority:g} m of authority"
                )
        print(
            f"  Level 2 simulation ends at {simulation.positions[-1]:.0f} m "
            f"after {simulation.duration:.2f}s (including station dwells)"
        )
    print(f"Timeline: {len(events)} events")
    for event in events:
        detail = f": {event['message']!r}" if event["type"] == "system_message" else ""
        print(f"  {event['time_seconds']:8.3f}s  {event['type']}{detail}")
    print(f"Rendering {frame_count} frames at {args.fps} fps ({width}x{height})...")

    try:
        for frame_index in range(frame_count):
            elapsed = min(frame_index / args.fps, total_duration)

            while aws_event_index < len(aws_state_events) and aws_state_events[aws_event_index][0] <= elapsed + 1e-9:
                aws_active = aws_state_events[aws_event_index][1]
                aws_event_index += 1
            set_aws_state(root, aws_active)

            while ato_event_index < len(ato_events) and ato_events[ato_event_index]["time_seconds"] <= elapsed + 1e-9:
                ato_active = True
                ato_event_index += 1

            ato_motion = None
            station_dwell_remaining = None
            if elapsed < ntc_acceleration_duration:
                speed_mph = initial_speed + (
                    acceleration * elapsed / MPH_TO_MPS
                )
                speed_mph = min(target_speed, speed_mph)
                transition_elapsed = None
                phase = "NTC — accelerating"
                configure_ntc_start(root)

            elif elapsed < announcement_time:
                # The train has reached target speed but the transition event
                # has not yet been scheduled to occur.
                speed_mph = target_speed
                transition_elapsed = None
                phase = "NTC — at target speed"
                configure_ntc_start(root)

            else:
                transition_elapsed = elapsed - announcement_time

                if elapsed < level2_start_time:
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
                            ato_motion = "braking"
                    else:
                        position, speed_mph, authority = simulation.state_at(
                            level2_elapsed
                        )
                        ato_motion = simulation.motion_state_at(level2_elapsed)
                        for dwell_start, dwell_end, _station_name in simulation.station_dwells:
                            if dwell_start - 1e-9 <= level2_elapsed < dwell_end - 1e-9:
                                station_dwell_remaining = max(
                                    0.0, dwell_end - level2_elapsed
                                )
                                break
                        permitted_mph = (
                            permitted_speed_mps(authority, position) / MPH_TO_MPS
                        )
                        planning_area.update(authority, position)
                        line_label.update(line_name_at(authority, position))
                        braking_curve_mph, braking_target_mph = (
                            simulation.braking_indication(
                                authority, position, speed_mph
                            )
                        )
                        station_braking_mph = simulation.station_braking_curve_mph(
                            authority, position
                        )
                        speed_hook.update(
                            permitted_mph,
                            braking_curve_mph,
                            braking_target_mph,
                            station_braking_mph,
                        )
                        if authority is None:
                            phase = "L2 — no movement authority"
                        elif speed_mph <= 0.0:
                            phase = f"L2 — stopped ({authority.ma_id})"
                        else:
                            phase = (
                                f"L2 — {authority.ma_id}, {position:.0f} m, "
                                f"permitted {permitted_mph:.0f} mph"
                            )

            # ATO is automatically disengaged while the train is dwelling at
            # a station. Its pre-dwell state is retained in ato_active, so it
            # is restored when the dwell timer expires.
            in_station_dwell = station_dwell_remaining is not None
            set_ato_state(
                root,
                ato_active and not in_station_dwell,
                None if in_station_dwell else ato_motion,
            )
            set_fasdo_state(
                root,
                in_station_dwell,
                station_dwell_remaining or 0.0,
            )
            message_display.update(elapsed)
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
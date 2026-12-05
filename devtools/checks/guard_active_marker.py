"""Read one active-test deadline for the guarded worker plan."""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


def active_test_timeout(
    path: Path, timeout_seconds: float | None
) -> tuple[str, float] | None:
    """Read the atomic pytest node marker and return its elapsed duration."""
    if timeout_seconds is None:
        raise ValueError("active-test timeout is missing")
    try:
        raw = path.read_text(encoding="utf-8")
    except FileNotFoundError:
        return None
    marker_value: object = json.loads(raw)
    marker = string_keyed_mapping(marker_value)
    if marker is None:
        raise TypeError("active-test marker must contain an object")
    nodeid = marker.get("nodeid")
    started = marker.get("started_monotonic")
    deadline = marker.get("deadline_monotonic")
    if not isinstance(nodeid, str) or not nodeid:
        raise ValueError("active-test marker has no node ID")
    if type(started) is int:
        started_value = float(started)
    elif type(started) is float:
        started_value = started
    else:
        raise ValueError("active-test marker has invalid timing fields")
    if type(deadline) is int:
        deadline_value = float(deadline)
    elif type(deadline) is float:
        deadline_value = deadline
    else:
        raise ValueError("active-test marker has invalid timing fields")
    if not math.isfinite(started_value) or not math.isfinite(deadline_value):
        raise ValueError("active-test marker timing must be finite")
    expected_deadline = started_value + timeout_seconds
    if not math.isclose(deadline_value, expected_deadline, rel_tol=0, abs_tol=0.01):
        raise ValueError("active-test marker deadline does not match policy")
    return nodeid, max(0.0, time.monotonic() - started_value)

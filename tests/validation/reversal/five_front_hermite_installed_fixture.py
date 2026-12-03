"""Exercise the installed 5rev10 open-front Hermite CLI without an endpoint."""

from __future__ import annotations

import contextlib
import io
import json
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_source() -> None:
    word = "512966670" + "3" * 341 + "9876543210" + "3" * 22
    word += "84615" + "3" * 254 + "84615" + "3" * 70 + "1"
    seed = int(word[::-1])
    value, origin = seed, 0
    for _ in range(12):
        prior = str(value)
        odd = 5 * int(prior[::-1])
        origin += len(prior) + 1 - len(str(odd))
        value = 5 * int(str(odd)[::-1])
    start, count = 382 - origin, 5
    digits = tuple(map(int, str(value)[::-1][start : start + count]))
    expected = [
        sum((-1) ** i * digit for i, digit in enumerate(digits)) % 16,
        sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(digits) if i) % 16,
    ]
    args = [
        "5rev10",
        "--seed",
        str(seed),
        "--nth",
        "24",
        "--no-value",
        "--max-state-bits",
        "6000",
        "--info",
        "spatial.hermite",
        "--info",
        "metrics",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        str(count),
        "--format",
        "json",
    ]
    captured = io.StringIO()
    with (
        patch.object(
            FiveReverseTerm, "_endpoint_value", side_effect=AssertionError("endpoint")
        ),
        patch.object(
            FiveReverseTerm,
            "packed_value",
            side_effect=AssertionError("packed endpoint"),
        ),
        contextlib.redirect_stdout(captured),
    ):
        assert main(args) == 0
    packet = json.loads(captured.getvalue())["info"]
    assert packet["spatial.hermite"]["coefficients"] == expected
    work = dict(
        packet["metrics"]["execution_metrics"]["construction"]["reflected_strip_work"]
    )
    assert work["front_admissions"] == work["front_band_hits"] == 1


if __name__ == "__main__":
    test_source()

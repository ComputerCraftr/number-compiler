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


def test_finite_wake() -> None:
    """Exercise real selected wake ports and the exhausted-clearance refusal."""
    for ticks, clearance in ((96, 201), (400, 401), (96, 95)):
        word = "512966670" + "3" * clearance + "4" + "137" * 45 + "7"
        seed = int(word[::-1])
        start, count = 20, 6
        expected = None
        if clearance >= ticks + 1:
            value = seed
            for _ in range(ticks):
                value = 5 * int(str(value)[::-1])
            digits = tuple(map(int, str(value)[::-1][start : start + count]))
            expected = [
                sum((-1) ** i * digit for i, digit in enumerate(digits)) % 16,
                sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(digits) if i)
                % 16,
            ]
        args = [
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--no-value",
            "--max-state-bits",
            "8192",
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
                FiveReverseTerm,
                "_endpoint_value",
                side_effect=AssertionError("endpoint"),
            ),
            patch.object(
                FiveReverseTerm, "_next", side_effect=AssertionError("physical replay")
            ),
            contextlib.redirect_stdout(captured),
        ):
            status = main(args)
        assert status == (3 if expected is None else 0), (status, captured.getvalue())
        packet = json.loads(captured.getvalue())["info"]
        hermite = packet["spatial.hermite"]
        work = dict(
            packet["metrics"]["execution_metrics"]["construction"][
                "reflected_strip_work"
            ]
        )
        if expected is None:
            assert hermite["status"] == "unavailable"
            assert work.get("ordered_stage_cells", 0) == 0
        else:
            assert hermite["coefficients"] == expected
            assert work["ordered_stage_cells"] == count
            assert work["wake_admissions"] == work["wake_band_hits"] == 1
            assert work["contact_packed_digits"] == len(word)
            assert work["wake_source_digits"] == len("512966670") + clearance
            assert work["contact_local_cells"] == 258 and work["stage_checks"] == 12


if __name__ == "__main__":
    test_source()
    test_finite_wake()

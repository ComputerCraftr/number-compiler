"""Installed finite Y1 ordinary-CF source and refusal controls."""

from __future__ import annotations

import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from typing import Any
from unittest.mock import patch

from number_compiler.api.cli import main


def run(n: int, count: int, *extra: str) -> tuple[int, dict[str, Any]]:
    output = StringIO()
    with redirect_stdout(output), redirect_stderr(StringIO()):
        status = main(
            [
                "2rev10",
                "--seed",
                "sqrt(8)",
                "--nth",
                "2",
                "--format",
                "json",
                "--info",
                "arithmetic.continued-fraction",
                "--continued-fraction-source-digits",
                str(n),
                "--continued-fraction-coefficients",
                str(count),
                *extra,
            ],
            shared_cache=False,
        )
    return status, json.loads(output.getvalue())


def run_physical(
    seed: str,
    cut: int,
    work: int,
    family: str = "2rev10",
    geometry: tuple[int, int] | None = None,
    coefficients: int = 1,
    *,
    expected_error: str | None = None,
    cut_mode: str | None = None,
    state_bits: int | None = None,
    ticks: int = 2,
    max_steps: int | None = None,
    source_digits: int | None = None,
) -> tuple[int, dict[str, Any]]:
    output = StringIO()
    error = StringIO()
    with redirect_stdout(output), redirect_stderr(error):
        status = main(
            [
                family,
                *(
                    []
                    if geometry is None
                    else ["--radix", str(geometry[0]), "--multiplier", str(geometry[1])]
                ),
                "--seed",
                seed,
                "--nth",
                str(ticks),
                *([] if max_steps is None else ["--max-steps", str(max_steps)]),
                "--format",
                "json",
                "--no-value",
                "--info",
                "arithmetic.continued-fraction",
                "--continued-fraction-source-digits",
                str(cut if source_digits is None else source_digits),
                "--continued-fraction-coefficients",
                str(coefficients),
                "--continued-fraction-physical-cut",
                str(cut),
                *(
                    []
                    if cut_mode is None
                    else ["--continued-fraction-cut-mode", cut_mode]
                ),
                "--continued-fraction-max-work",
                str(work),
                *(
                    []
                    if state_bits is None
                    else [
                        "--max-state-bits",
                        str(state_bits),
                        "--continued-fraction-max-source-digits",
                        "4096",
                    ]
                ),
            ],
            shared_cache=False,
        )
    if expected_error is not None:
        assert status == 2 and error.getvalue() and expected_error in error.getvalue()
        assert not output.getvalue()
        return status, {}
    return status, json.loads(output.getvalue())


def check_physical_matrix() -> None:
    # The one-place cut 52 reverses to 25, doubles to 50, then 05 doubles
    # to 10. At the authenticated scale the exact result is 1.
    for depth, expected_status in ((1, 0), (2, 3)):
        status, packet = run_physical("sqrt(28)", 1, 1_000_000_000, coefficients=depth)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == expected_status and info["coefficients"] == [1]
        assert info["complete"] == (depth == 1) and info["endpoint_side"] == "exact"
    run_physical(
        "sqrt(2)",
        9,
        1_000_000_000,
        "coprime-reverse-cut",
        (5, 2),
        expected_error="no integer marker",
    )
    cases: list[list[int]] = json.load(sys.stdin)
    assert len(cases) == len({(row[0], row[1]) for row in cases}) == 64
    for radix, multiplier, width, a, b, rational_width, c, d in cases:
        for seed, first_width, expected, topology in (
            ("sqrt(2)", width, [a, b], "finite_quadratic_radix_cut"),
            (f"1/{radix**2 + 1}", rational_width, [c, d], "finite_radix_cut_phase"),
        ):
            status, packet = run_physical(
                seed, 8, 1_000_000_000, "coprime-reverse-cut", (radix, multiplier), 2
            )
            info = packet["info"]["arithmetic.continued-fraction"]
            assert status == 0 and packet["family"] == "coprime-reverse-cut"
            assert info["complete"] and info["coefficients"] == expected
            assert (info["radix"], info["multiplier"]) == (radix, multiplier)
            assert info["first_width"] == first_width
            assert info["topology"] == topology and info["work_used"] > 0
            if seed == "sqrt(2)":
                assert info["source_width"] == 1 and info["endpoint_side"] == "exact"
            else:
                assert info["phase"] == 0 and info["first_side"] == "below"


def check_finite_rational_matrix() -> None:
    cases: list[list[Any]] = json.load(sys.stdin)
    assert len(cases) == 320
    assert len({(row[0], row[1]) for row in cases}) == 64
    assert len({(row[0], row[1], row[2]) for row in cases}) == 320
    assert {row[2] for row in cases} == {
        "mixed",
        "terminating",
        "zero",
        "decrease",
        "short",
    }
    for (
        radix,
        multiplier,
        label,
        numerator,
        denominator,
        source_width,
        first_width,
        coefficients,
    ) in cases:
        status, packet = run_physical(
            f"{numerator}/{denominator}",
            5,
            1_000_000_000,
            "coprime-reverse-cut",
            (radix, multiplier),
            coefficients=len(coefficients),
            cut_mode="finite",
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and packet["family"] == "coprime-reverse-cut"
        assert info["topology"] == "finite_rational_radix_cut"
        assert info["source"] == {"numerator": numerator, "denominator": denominator}
        assert info["cut"] == 5 and info["source_digits"] == 5
        assert (info["radix"], info["multiplier"]) == (radix, multiplier)
        assert info["complete"] and info["coefficients"] == coefficients
        assert info["source_width"] == source_width
        assert info["first_width"] == first_width
        assert info["endpoint_side"] == "exact"
        if label in ("zero", "short"):
            assert source_width == first_width == 0 and coefficients == [0]

    status, packet = run_physical(
        "1/110", 5, 1, "coprime-reverse-cut", (10, 3), cut_mode="finite"
    )
    assert status == 2 and packet["status"] == "budget_exhausted"
    run_physical(
        "sqrt(2)",
        5,
        1_000_000_000,
        "coprime-reverse-cut",
        (10, 3),
        cut_mode="finite",
        expected_error="finite cut mode requires a rational source",
    )


def check_rational_phase_matrix() -> None:
    cases: list[list[Any]] = json.load(sys.stdin)
    assert len(cases) == len({(row[0], row[1]) for row in cases}) == 64
    for radix, multiplier, numerator, denominator, coefficients in cases:
        # The period is 00(b-1)(b-1). The fourth digit authenticates
        # the return but must never enter the three-column reversal.
        status, packet = run_physical(
            f"1/{radix**2 + 1}",
            3,
            1_000_000_000,
            "coprime-reverse-cut",
            (radix, multiplier),
            cut_mode="phase",
            source_digits=4,
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and info["coefficients"] == [0]
        assert (info["cut"], info["source_digits"], info["period_length"]) == (3, 4, 4)
        assert info["phase"] == 3 and info["first_width"] == 1

        status, packet = run_physical(
            f"{numerator}/{denominator}",
            13,
            1_000_000_000,
            "coprime-reverse-cut",
            (radix, multiplier),
            coefficients=1,
            cut_mode="phase",
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and packet["family"] == "coprime-reverse-cut"
        assert info["topology"] == "finite_radix_cut_phase"
        assert info["source"] == {"numerator": numerator, "denominator": denominator}
        assert (info["radix"], info["multiplier"]) == (radix, multiplier)
        assert info["cut"] == info["source_digits"] == 13
        assert info["preperiod"] == 1 and info["period_length"] == 4
        assert info["first_width"] == 1
        assert info["first_side"] == "below"
        assert info["endpoint_side"] == "unresolved"
        assert info["work_used"] > 0
        assert info["complete"] and info["coefficients"] == coefficients[:1]

        status, packet = run_physical(
            f"1/{radix**2}",
            2,
            1_000_000_000,
            "coprime-reverse-cut",
            (radix, multiplier),
            coefficients=2,
            cut_mode="phase",
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and info["complete"]
        assert info["coefficients"] == [0, radix**2 // multiplier**2]
        assert (info["preperiod"], info["period_length"]) == (2, 1)
        assert info["first_width"] == 0 and info["endpoint_side"] == "lower"

    for seed, transient, first_side, coefficient in (
        ("1/8", 3, "above", 1),
        ("0", 0, "exact", 0),
        ("1", 0, "above", 0),
    ):
        status, packet = run_physical(
            seed, 13, 1_000_000_000, "coprime-reverse-cut", (10, 3), cut_mode="phase"
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and info["coefficients"] == [coefficient]
        assert info["first_width"] == 0 and info["first_side"] == first_side
        assert info["preperiod"] == transient and info["period_length"] == 1
        assert info["endpoint_side"] == "lower"

    run_physical(
        "999",
        1,
        1_000_000_000,
        "coprime-reverse-cut",
        (10, 3),
        cut_mode="phase",
        expected_error="first width is not stable",
    )

    for depth, expected_status in ((1, 0), (2, 3)):
        status, packet = run_physical(
            "7/11",
            2,
            1_000_000_000,
            "coprime-reverse-cut",
            (10, 3),
            depth,
            cut_mode="phase",
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == expected_status and info["coefficients"] == [24]
        assert info["complete"] == (depth == 1)

    status, packet = run_physical(
        "1/7",
        2,
        1_000_000_000,
        "coprime-reverse-cut",
        (10, 3),
        cut_mode="phase",
        state_bits=4096,
        source_digits=512,
    )
    info = packet["info"]["arithmetic.continued-fraction"]
    assert status == 0 and info["source_digits"] == 512 and info["cut"] == 2
    assert (info["period_length"], info["phase"]) == (6, 2)
    assert info["coefficients"] == [9] and info["endpoint_side"] == "unresolved"

    # The exact all-max branch must retain its side: a boundary is not a
    # licence to return the terminating representative's coefficient.
    status, packet = run_physical(
        "4/3",
        6,
        1_000_000_000,
        "coprime-reverse-cut",
        (10, 3),
        cut_mode="phase",
    )
    info = packet["info"]["arithmetic.continued-fraction"]
    assert status == 3 and not info["complete"] and info["coefficients"] == []
    assert info["topology"] == "finite_radix_cut_phase"
    assert info["first_width"] == 1 and info["first_side"] == "below"
    assert info["endpoint_side"] == "upper"


def check_marked_real_matrix() -> None:
    cases: list[list[Any]] = json.load(sys.stdin)
    assert len(cases) == 7
    assert {(row[1], row[4]) for row in cases} == {
        ("sqrt(2)", 180),
        ("sqrt(2)", 186),
        ("sqrt(2)", 193),
        ("pi", 5),
        ("e", 5),
        ("phi", 5),
        ("sqrt(1/2)", 5),
    }
    for (
        family,
        seed,
        radix,
        multiplier,
        cut,
        source_width,
        first_width,
        expected,
    ) in cases:
        geometry = None if family == "2rev10" else (radix, multiplier)
        status, packet = run_physical(
            seed,
            cut,
            10**15,
            family,
            geometry,
            len(expected),
            cut_mode="marked",
            state_bits=16384,
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and packet["family"] == family
        assert info["topology"] == "finite_real_radix_cut"
        assert (info["radix"], info["multiplier"]) == (radix, multiplier)
        assert info["cut"] == cut and info["source_digits"] == cut
        assert (info["source_width"], info["first_width"]) == (
            source_width,
            first_width,
        )
        assert info["endpoint_side"] == "exact"
        assert info["complete"] and info["coefficients"] == expected
        assert info["work_used"] > 0
    status, packet = run_physical(
        "sqrt(2)", 180, 1, cut_mode="marked", state_bits=16384
    )
    assert status == 2 and packet["status"] == "budget_exhausted"


def check_tick_matrix() -> None:
    cases: list[list[Any]] = json.load(sys.stdin)
    assert len(cases) == 64 * 3 * 3
    assert len({(r[0], r[1], r[2], r[3], r[4]) for r in cases}) == len(cases)
    for (
        radix,
        multiplier,
        mode,
        ticks,
        seed,
        source_width,
        first_width,
        expected,
    ) in cases:
        status, packet = run_physical(
            seed,
            5,
            10**15,
            "coprime-reverse-cut",
            (radix, multiplier),
            len(expected),
            cut_mode=mode,
            state_bits=16384,
            ticks=ticks,
            max_steps=ticks,
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and info["complete"]
        assert packet["index"] == ticks and info["ticks"] == ticks
        if seed == "root(3,2)":
            assert info["source"] == {"degree": 3, "numerator": 2, "denominator": 1}
        assert info["coefficients"] == expected and info["endpoint_side"] == "exact"
        assert (info["source_width"], info["first_width"]) == (
            source_width,
            first_width,
        )
        assert info["topology"] == (
            "finite_rational_radix_cut" if mode == "finite" else "finite_real_radix_cut"
        )
    for mode, seed in (("finite", "1/6"), ("marked", "sqrt(2)")):
        status, packet = run_physical(
            seed,
            5,
            1,
            "coprime-reverse-cut",
            (10, 3),
            cut_mode=mode,
            ticks=3,
            max_steps=3,
        )
        assert status == 2 and packet["status"] == "budget_exhausted"
        status, packet = run_physical(
            seed,
            5,
            10**15,
            "coprime-reverse-cut",
            (10, 3),
            cut_mode=mode,
            ticks=3,
            max_steps=2,
        )
        assert status == 2 and packet["status"] == "budget_exhausted"
    run_physical(
        "1/7",
        6,
        10**15,
        "coprime-reverse-cut",
        (10, 3),
        ticks=3,
        max_steps=3,
        expected_error="two physical ticks",
    )
    # Base-three fixed marked word 2101: reversal 1012, doubled = 2101.
    status, packet = run_physical(
        "64/3",
        1,
        10**7,
        "coprime-reverse-cut",
        (3, 2),
        cut_mode="finite",
        ticks=1_000_000,
        max_steps=1_000_000,
    )
    info = packet["info"]["arithmetic.continued-fraction"]
    assert status == 0 and packet["index"] == 1_000_000
    assert info["ticks"] == 1_000_000 and info["coefficients"] == [21]
    assert info["source_width"] == info["first_width"] == 3
    assert info["skipped_ticks"] == 999_998
    assert 0 < info["work_used"] <= 10**7


def check_marked_zero_root() -> None:
    for ticks in (1, 3, 4):
        for seed, mode in (("sqrt(0)", "marked"), ("0", "finite")):
            status, packet = run_physical(
                seed,
                5,
                10**9,
                "coprime-reverse-cut",
                (5, 2),
                1,
                cut_mode=mode,
                ticks=ticks,
                max_steps=ticks,
            )
            info = packet["info"]["arithmetic.continued-fraction"]
            assert status == 0 and packet["index"] == info["ticks"] == ticks
            assert info["coefficients"] == [0] and info["complete"]
            assert (info["source_width"], info["first_width"]) == (0, 0)
            assert info["endpoint_side"] == "exact" and info["work_used"] > 0
    status, packet = run_physical(
        "sqrt(0)", 5, 0, "coprime-reverse-cut", (5, 2), 1, cut_mode="marked"
    )
    assert status == 2 and packet["status"] == "budget_exhausted"


def main_fixture() -> None:
    status8, p8 = run(8, 9)
    status9, p9 = run(9, 9)
    a = p8["info"]["arithmetic.continued-fraction"]
    b = p9["info"]["arithmetic.continued-fraction"]
    assert status8 == 3 and not a["complete"] and len(a["coefficients"]) == 8
    assert (
        status9 == 0 and b["complete"] and b["coefficients"] == [*a["coefficients"], 39]
    )
    with patch(
        "number_compiler.sequences.double_reverse.y1_continued_fraction.isqrt"
    ) as source:
        assert run(9, 9, "--continued-fraction-max-source-digits", "8")[0] != 0
        assert run(9, 9, "--continued-fraction-max-coefficients", "8")[0] != 0
        assert run(9, 0)[0] == 0
        source.assert_not_called()
    with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
        try:
            main(
                [
                    "2rev10",
                    "--seed",
                    "sqrt(8)",
                    "--nth",
                    "2",
                    "--info",
                    "arithmetic.continued-fraction",
                    "--continued-fraction-source-digits",
                    "9",
                    "--continued-fraction-coefficients",
                    "9",
                    "--trace",
                ],
                shared_cache=False,
            )
        except SystemExit as exc:
            assert exc.code != 0
        else:
            raise AssertionError("trace unexpectedly accepted")
    for seed, cut, coefficient, side in (
        ("4/3", 6, 5, "below"),
        ("28/3", 6, 17, "above"),
        ("1/7", 12, 5, "below"),
    ):
        status, packet = run_physical(seed, cut, 1_000_000_000)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and packet["value"] is None
        assert info["topology"] == "finite_radix_cut_phase"
        assert info["cut"] == info["source_digits"] == cut
        assert info["coefficients"] == [coefficient] and info["first_side"] == side
        assert info["endpoint_side"] == "unresolved" and info["work_used"] > 0
    for family, seed, coefficient in (
        ("2rev10", "1/7", 5),
        ("5rev10", "1/7", 25),
        ("2rev6", "3/5", 0),
        ("3rev6", "2/5", 0),
        ("2rev14", "1/3", 16),
    ):
        status, packet = run_physical(seed, 12, 1_000_000_000, family)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and packet["family"] == family
        assert info["coefficients"] == [coefficient] and info["complete"]
        assert info["cut"] == 12 and info["work_used"] > 0
        with patch(
            "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
        ) as source:
            status, packet = run_physical(seed, 12, 1, family)
            assert status == 2 and packet["status"] == "budget_exhausted"
            source.assert_not_called()
    for radix, multiplier, seed, coefficient in (
        (10, 3, "1/7", 9),
        (8, 3, "1/5", 10),
        (16, 3, "2/5", 6),
        (12, 5, "1/5", 53),
        (5, 2, "1/3", 4),
    ):
        status, packet = run_physical(
            seed, 12, 1_000_000_000, "coprime-reverse-cut", (radix, multiplier)
        )
        info = packet["info"]["arithmetic.continued-fraction"]
        assert status == 0 and info["coefficients"] == [coefficient]
        assert (info["radix"], info["multiplier"]) == (radix, multiplier)
        with patch(
            "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
        ) as source:
            status, packet = run_physical(
                seed, 12, 1, "coprime-reverse-cut", (radix, multiplier)
            )
            assert status == 2 and packet["status"] == "budget_exhausted"
            source.assert_not_called()
    status, packet = run_physical(
        "4/3", 6, 1_000_000_000, "coprime-reverse-cut", (10, 3)
    )
    info = packet["info"]["arithmetic.continued-fraction"]
    assert (
        status == 3 and info["endpoint_side"] == "upper" and info["coefficients"] == []
    )
    status, packet = run_physical(
        "sqrt(2)", 8, 1_000_000_000, "coprime-reverse-cut", (5, 2)
    )
    info = packet["info"]["arithmetic.continued-fraction"]
    assert status == 0 and info["coefficients"] == [5]
    assert info["topology"] == "finite_quadratic_radix_cut"
    assert info["endpoint_side"] == "exact" and info["work_used"] > 0
    partial_status, partial_packet = run_physical("4/3", 1, 1_000_000_000)
    partial = partial_packet["info"]["arithmetic.continued-fraction"]
    assert (
        partial_status == 3
        and not partial["complete"]
        and partial["coefficients"] == []
    )
    with patch(
        "number_compiler.arithmetic.fields.backward_radix.paired_rational_radix_source"
    ) as source:
        status, packet = run_physical("4/3", 6, 1)
        assert status == 2 and packet["status"] == "budget_exhausted"
        source.assert_not_called()
    output = StringIO()
    with redirect_stdout(output), redirect_stderr(StringIO()):
        assert (
            main(
                ["2rev10", "--seed", "1/7", "--nth", "2", "--format", "json"],
                shared_cache=False,
            )
            == 0
        )
    assert json.loads(output.getvalue())["value"] == "37/65"
    print(json.dumps({"n8": status8, "n9": status9, "checked": len(b["coefficients"])}))


if __name__ == "__main__":
    if sys.argv[2:] == ["physical-matrix"]:
        check_physical_matrix()
    elif sys.argv[2:] == ["finite-matrix"]:
        check_finite_rational_matrix()
    elif sys.argv[2:] == ["phase-matrix"]:
        check_rational_phase_matrix()
    elif sys.argv[2:] == ["tick-matrix"]:
        check_tick_matrix()
    elif sys.argv[2:] == ["marked-zero-root"]:
        check_marked_zero_root()
    elif sys.argv[2:] == ["marked-real-matrix"]:
        check_marked_real_matrix()
    elif not sys.argv[2:]:
        main_fixture()
    else:
        raise ValueError("unknown installed CF check")

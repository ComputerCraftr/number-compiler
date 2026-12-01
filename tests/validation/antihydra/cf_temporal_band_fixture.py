"""Installed public fixed-cut products against an independent literal fold."""

from __future__ import annotations

import contextlib
import io
import json
from importlib.metadata import distribution
from typing import cast
from unittest.mock import patch

from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal


def literal(
    exponent: int, cut: int, width: int, rows: int, modulus: int
) -> list[list[int]]:
    a, b, c, d = 1, 0, 0, 1
    decimal_modulus = int(10**cut)
    scale = int(10 ** (cut - width))
    for row in range(rows):
        value = pow(5, exponent + row, decimal_modulus) // scale
        for digit in f"{value:0{width}d}":
            coefficient = int(digit) + 1
            a, b, c, d = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
    return [[a, b], [c, d]]


def _matrix_and_work(output: str) -> tuple[object, dict[str, int]]:
    response = cast(dict[str, object], json.loads(output))
    info = cast(dict[str, object], response["info"])
    packet = cast(dict[str, object], info["arithmetic.continued-fraction"])
    return packet["matrix"], cast(dict[str, int], packet["work"])


def main() -> None:
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    for modulus, group in ((5, 60), (25, 300)):
        period = 4 * group
        for width in (1, 2, 3):
            for rows in (
                0,
                1,
                period // 2 - 1,
                period // 2,
                period // 2 + 1,
                period - 2,
                period - 1,
                period,
            ):
                args = [
                    "antihydra",
                    "--nth",
                    "0",
                    "--no-value",
                    "--format",
                    "json",
                    "--info",
                    "arithmetic.continued-fraction",
                    "--continued-fraction-temporal-band",
                    f"11,4,{width},{rows}",
                    "--modulus",
                    str(modulus),
                    "--max-observer-terms",
                    "4096",
                ]
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    if rows in (0, period):
                        with patch.object(
                            temporal,
                            "pow",
                            side_effect=AssertionError("source opened"),
                            create=True,
                        ):
                            code = run(args, shared_cache=False)
                    else:
                        code = run(args, shared_cache=False)
                assert code == 0
                matrix, work = _matrix_and_work(output.getvalue())
                assert matrix == literal(11, 4, width, rows, modulus)
                if rows in (0, period):
                    assert work == {
                        "rows": 0,
                        "digits": 0,
                        "digit_folds": 0,
                        "matrix_joins": 0,
                    }
                elif rows in (period - 2, period - 1):
                    assert work["rows"] == period - rows
                    assert work["digits"] == (period - rows) * width

    args = [
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-temporal-band",
        "4,4,2,19",
        "--modulus",
        "25",
    ]
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        code = run(args, shared_cache=False)
    assert code == 0
    matrix, work = _matrix_and_work(output.getvalue())
    assert matrix == literal(4, 4, 2, 19, 25)
    assert work == {"rows": 4, "digits": 8, "digit_folds": 8, "matrix_joins": 4}

    # One real public request crosses the half period but not the full period.
    # Literal folding remains independent of either periodic implementation.
    args = [
        "antihydra",
        "--nth",
        "0",
        "--no-value",
        "--format",
        "json",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-temporal-band",
        "13,13,1,3000",
        "--modulus",
        "5",
        "--max-observer-terms",
        "3000",
    ]
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        code = run(args, shared_cache=False)
    assert code == 0
    matrix, work = _matrix_and_work(output.getvalue())
    assert matrix == literal(13, 13, 1, 3000, 5)
    assert work["rows"] == 1024
    assert work["digits"] == 1024


if __name__ == "__main__":
    main()

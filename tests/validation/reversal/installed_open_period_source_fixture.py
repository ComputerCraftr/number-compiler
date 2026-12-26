"""Exercise the installed one-crossing open rational source and console."""

import argparse
import contextlib
import importlib.metadata
import io
import json
import os
import subprocess
import sys
import time
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import number_compiler
from number_compiler import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.kernels import reflected_multiply_module
from number_compiler.sequences.double_reverse import open_period_source, rational


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    parser.add_argument(
        "--family", choices=("2rev6", "3rev6", "5rev10", "2rev14"), required=True
    )
    parser.add_argument("--case", choices=("long", "short", "preperiod"), required=True)
    parser.add_argument("--cache", choices=("fresh", "polluted"), required=True)
    parser.add_argument("--enabled", choices=("0", "1"), required=True)
    args = parser.parse_args()
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("package is not installed in the active environment")
    native = getattr(reflected_multiply_module(), "open_period_source", None)
    if (callable(native)) != (args.mode == "native"):
        raise ValueError("native source inventory does not match wheel kind")
    short = Fraction(3, 5) if args.family in ("2rev6", "3rev6") else Fraction(2, 3)
    seed = {
        "long": Fraction(1, 257),
        "short": short,
        "preperiod": Fraction(1, 514),
    }[args.case]
    family = FamilyId(args.family)
    os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", None)
    os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", None)
    baseline = NumberCompiler(shared_cache=False).nth_rational_reverse(seed, 2, family)
    compiler = NumberCompiler(shared_cache=False)
    if args.cache == "polluted":
        for numerator in range(1, 9):
            compiler.nth_rational_reverse(Fraction(numerator, 19), 2, family)
    os.environ["NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE"] = args.enabled
    native_calls = 0
    python_digits = 0
    native_source_digits = 0
    native_h_cells = 0
    original_next: Callable[[int, int, int], tuple[int, int]] = vars(rational)["_next"]

    def counted_next(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        nonlocal python_digits
        python_digits += 1
        return original_next(remainder, denominator, radix)

    def counted_native(*values: int) -> object:
        nonlocal native_calls, native_source_digits, native_h_cells
        native_calls += 1
        if not callable(native):
            raise AssertionError("native source is absent")
        proposal: object = native(*values)
        if isinstance(proposal, tuple):
            fields = cast(tuple[object, ...], proposal)
            if len(fields) == 2:
                source, output = fields
                if isinstance(source, bytes) and isinstance(output, bytes):
                    native_source_digits += len(source)
                    native_h_cells += len(output)
            return fields
        return proposal

    patch.object(rational, "_next", counted_next).start()
    if callable(native):
        patch.object(
            open_period_source,
            "reflected_multiply_module",
            lambda: SimpleNamespace(open_period_source=counted_native),
        ).start()
    timings: list[float] = []
    for _ in range(2):
        start = time.perf_counter()
        result = compiler.nth_rational_reverse(seed, 2, family)
        timings.append(time.perf_counter() - start)
        if result != baseline:
            raise ValueError("installed API result differs from baseline")
    expected_hits = (
        2
        if args.mode == "native" and args.enabled == "1" and args.case == "long"
        else 0
    )
    if native_calls != expected_hits or (expected_hits and python_digits != 0):
        raise ValueError("installed API route counters disagree")
    if expected_hits and (native_source_digits, native_h_cells) != (512, 514):
        raise ValueError("installed API source work bounds disagree")
    api_hits, api_digits = native_calls, python_digits
    api_source_digits, api_h_cells = native_source_digits, native_h_cells
    native_calls = python_digits = 0
    (entry,) = importlib.metadata.distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        status = entry.load()([args.family, "--seed", str(seed), "--nth", "2"])
    if status != 0 or output.getvalue().strip() != str(baseline):
        raise ValueError("installed CLI result differs from baseline")
    if native_calls != expected_hits // 2 or (native_calls and python_digits != 0):
        raise ValueError("installed CLI route counters disagree")
    console = Path(sys.executable).with_name("number-compiler")
    actual = subprocess.run(
        [str(console), args.family, "--seed", str(seed), "--nth", "2"],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if actual.stdout.strip() != str(baseline):
        raise ValueError("installed console result differs from baseline")
    print(
        json.dumps(
            {
                "mode": args.mode,
                "family": args.family,
                "case": args.case,
                "cache": args.cache,
                "enabled": args.enabled,
                "answer": str(baseline),
                "api_native_calls": api_hits,
                "api_python_digits": api_digits,
                "api_native_source_digits": api_source_digits,
                "api_native_h_cells": api_h_cells,
                "cli_native_calls": native_calls,
                "cli_python_digits": python_digits,
                "api_instrumented_seconds": timings,
                "console_exit": actual.returncode,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()

"""Count source/check work and native crossings for installed XOR high support."""

import argparse
import builtins
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from types import FrameType
from unittest.mock import patch

import number_compiler
from number_compiler import NumberCompiler
from number_compiler.arithmetic.carry import octal_spatial_action
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band, fixed_marker_check


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    parser.add_argument("--source", choices=("rational", "root", "pi"), required=True)
    parser.add_argument("--multiplier", type=int, choices=(2, 3), required=True)
    args = parser.parse_args()
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("package is not installed in the active environment")
    sources: dict[str, Fraction | RootSeed | PiOffset] = {
        "rational": Fraction(8, 7),
        "root": RootSeed(2, Fraction(2)),
        "pi": PiOffset(120),
    }
    source = sources[args.source]
    seed = {"rational": "8/7", "root": "sqrt(2)", "pi": "120+pi"}[args.source]
    os.environ.pop("NUMBER_COMPILER_REV8_WORD_RAM", None)
    expected = (
        NumberCompiler(shared_cache=False)
        .xor_real(source, args.multiplier)
        .high_support(high_scan=12, fractional_digits=12)
    )
    selected = octal_spatial_action.octal_selected_kernel()
    all_rows = octal_spatial_action.octal_word_kernel()
    if (selected is not None or all_rows is not None) != (args.mode == "native"):
        raise ValueError("native octal inventory does not match wheel kind")
    native = selected if selected is not None else all_rows
    counts = {
        "reads": 0,
        "checks": 0,
        "source_acquisitions": 0,
        "producer_divmods": 0,
        "producer_scalar_steps": 0,
        "seam_steps": 0,
        "checker_divmods": 0,
        "native_calls": 0,
    }

    def issue_divmod(left: int, right: int) -> tuple[int, int]:
        counts["producer_divmods"] += 1
        if type(source) is Fraction and right == source.denominator:
            counts["source_acquisitions"] += 1
        return builtins.divmod(left, right)

    def check_divmod(left: int, right: int) -> tuple[int, int]:
        counts["checker_divmods"] += 1
        return builtins.divmod(left, right)

    def counted_native(*values: int) -> object:
        counts["native_calls"] += 1
        if native is None:
            raise AssertionError("native octal kernel is absent")
        return native(*values)

    def profile(frame: FrameType, event: str, _arg: object) -> None:
        if event != "call":
            return
        if (
            frame.f_code.co_name == "fixed_marker_band"
            and frame.f_code.co_filename.endswith("/xor_rev8/fixed_marker_band.py")
        ):
            counts["reads"] += 1
        elif frame.f_code.co_name == "check_fixed_marker_witness":
            counts["checks"] += 1
        elif frame.f_code.co_name == "octal_scalar_step" and frame.f_back is not None:
            if frame.f_back.f_code.co_filename.endswith(
                "/xor_rev8/fixed_marker_query.py"
            ):
                counts["seam_steps"] += 1
            else:
                counts["producer_scalar_steps"] += 1
        elif (
            type(source) is RootSeed
            and frame.f_code.co_name == "integer_root"
            and frame.f_back is not None
            and frame.f_back.f_code.co_name == "ensure_fraction"
        ):
            counts["source_acquisitions"] += 1

    # Count the producer binding only. The independent checker also issues
    # certified floors, and a cache hit should not count as a fresh floor.
    os.environ["NUMBER_COMPILER_REV8_WORD_RAM"] = "1"
    previous = sys.getprofile()
    with (
        patch.object(
            fixed_marker_band,
            "certified_scaled_floor",
            wraps=vars(fixed_marker_band)["certified_scaled_floor"],
        ) as floors,
        patch.object(fixed_marker_band, "divmod", issue_divmod, create=True),
        patch.object(fixed_marker_check, "divmod", check_divmod, create=True),
        patch.object(
            octal_spatial_action,
            "octal_selected_kernel",
            lambda: counted_native if selected is not None else None,
        ),
        patch.object(
            octal_spatial_action,
            "octal_word_kernel",
            lambda: (
                counted_native if selected is None and all_rows is not None else None
            ),
        ),
    ):
        try:
            sys.setprofile(profile)
            actual = (
                NumberCompiler(shared_cache=False)
                .xor_real(source, args.multiplier)
                .high_support(high_scan=12, fractional_digits=12)
            )
        finally:
            sys.setprofile(previous)
    if type(source) is PiOffset:
        counts["source_acquisitions"] = floors.call_count
    expected_reads = 3
    if (
        actual != expected
        or counts["checks"] != expected_reads
        or counts["reads"] != expected_reads
    ):
        raise ValueError("installed high-support result or independent checks differ")
    if counts["native_calls"] != (1 if args.mode == "native" else 0):
        raise ValueError("installed high-support native crossing count differs")
    # Fixed 12+12 digit observations: count the shared scalar action and seam
    # separately, including the pure fallback's 12 high-band steps.
    source_limit = {"rational": 17, "root": 2, "pi": 3}[args.source]
    producer_limit = {"rational": 80, "root": 85, "pi": 97}[args.source]
    checker_limit = {"rational": 88, "root": 111, "pi": 128}[args.source]
    producer_work = (
        counts["producer_divmods"]
        + counts["producer_scalar_steps"]
        + counts["seam_steps"]
    )
    if not (
        0 < counts["source_acquisitions"] <= source_limit
        and counts["seam_steps"] == actual.zero_from_exponent
        and 0 < producer_work <= producer_limit
        and 0 < counts["checker_divmods"] <= checker_limit
    ):
        raise ValueError("installed high-support source work exceeded its bound")
    console = Path(sys.executable).with_name("number-compiler")
    command = [
        str(console),
        f"xor{args.multiplier}rev8",
        "--seed",
        seed,
        "--nth",
        "2",
        "--format",
        "json",
    ]
    packet = json.loads(
        subprocess.run(
            command, check=True, capture_output=True, text=True, timeout=30
        ).stdout
    )
    if packet["floor"] != str(actual.floor_value):
        raise ValueError("installed console floor differs from checked owner")
    print(
        json.dumps(
            {
                "mode": args.mode,
                "source": args.source,
                "multiplier": args.multiplier,
                "floor": str(actual.floor_value),
                "integer": actual.integer_component,
                "zero_from": actual.zero_from_exponent,
                **counts,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()

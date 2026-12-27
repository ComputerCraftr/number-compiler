"""Compare two immediate source queries before reference and instrumentation."""

import argparse
import json
import os
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from types import FrameType
from typing import cast

CASES = (
    "hit",
    "equation",
    "broken",
    "nonstationary",
    "two_hit",
    "two_broken",
    "two_equation",
)
FLAG = "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--child", action="store_true")
    parser.add_argument("mode", choices=("native", "pure"))
    parser.add_argument("--case", choices=CASES)
    parser.add_argument("--enabled", choices=("0", "1"))
    args = parser.parse_args()
    if not args.child:
        for case in CASES:
            for enabled in ("0", "1"):
                env = os.environ.copy()
                env[FLAG] = enabled
                t = time.perf_counter_ns()
                p = subprocess.run(
                    [
                        sys.executable,
                        "-IB",
                        __file__,
                        "--child",
                        args.mode,
                        "--case",
                        case,
                        "--enabled",
                        enabled,
                    ],
                    env=env,
                    text=True,
                    capture_output=True,
                    check=True,
                )
                report = json.loads(p.stdout)
                report["process_total_ns"] = time.perf_counter_ns() - t
                print(json.dumps(report), flush=True)
        return
    if (
        args.case is None
        or args.enabled is None
        or os.environ.get(FLAG) != args.enabled
    ):
        parser.error("child requires the flag before launch")
    import number_compiler
    from number_compiler import kernels
    from number_compiler.arithmetic.carry.ordered_radix_response import (
        OrderedRadixResponse,
    )
    from number_compiler.resources.budget_exhausted import BudgetExhausted
    from number_compiler.sequences.double_reverse.radix_window import root_even_band

    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("not an installed package")
    two_phase = args.case.startswith("two_")
    digits: list[int] = (
        list((9, 5 if args.case == "two_equation" else 4) * 5)
        if two_phase
        else list((9, 4, 1 if args.case == "equation" else 0) * 4)
    )
    if args.case == "broken":
        digits[-1] = 1
    if args.case == "nonstationary":
        digits[0] += 1
    if args.case == "two_broken":
        digits[-1] += 1
    prefix = 30 if two_phase else 24
    pairs = 6 if two_phase else 3
    count = prefix + len(digits) - 2 * pairs
    start = 1 - count - pairs
    width = prefix + len(digits)
    encoded = 0
    for digit in digits:
        encoded = encoded * 14 + digit
    source = Fraction(encoded * encoded + 1)

    def read() -> tuple[int, ...]:
        return root_even_band(
            source,
            2 * pairs,
            start,
            count,
            max_steps=2 * pairs,
            max_state_bits=4096,
            max_work=20000,
            radix=14,
            multiplier=2,
        )

    t = time.perf_counter_ns()
    first = read()
    first_ns = time.perf_counter_ns() - t
    t = time.perf_counter_ns()
    second = read()
    second_ns = time.perf_counter_ns() - t
    os.environ[FLAG] = "0"
    reference = read()
    assert first == second == reference
    literal = bytearray(bytes(prefix) + bytes(digits))
    oracle = OrderedRadixResponse(14, 2)
    for _ in range(pairs):
        literal = oracle.open_window(literal)
    assert tuple(literal) == reference
    if args.case in ("hit", "broken", "two_hit", "two_broken"):
        assert reference == (0,) * (prefix - pairs) + tuple(digits[:-pairs])
    os.environ[FLAG] = args.enabled
    calls: list[str] = []

    def trace(_frame: FrameType, event: str, arg: object) -> None:
        if event == "c_call" and getattr(arg, "__name__", "") in (
            "checked_radix_window",
            "checked_periodic_radix_window",
        ):
            name = getattr(arg, "__name__", "")
            if isinstance(name, str):
                calls.append(name)

    previous = sys.getprofile()
    sys.setprofile(trace)
    try:
        assert read() == reference
    finally:
        sys.setprofile(previous)
    if args.mode == "pure" or args.enabled == "0":
        assert not calls
    else:
        assert calls == ["checked_periodic_radix_window"]
    reported_calls = calls.copy()
    calls.clear()
    sys.setprofile(trace)
    try:
        try:
            root_even_band(
                source,
                2 * pairs,
                start,
                count,
                max_steps=2 * pairs,
                max_state_bits=4096,
                max_work=1,
                radix=14,
                multiplier=2,
            )
        except BudgetExhausted:
            pass
        else:
            raise AssertionError("unfunded query must refuse")
    finally:
        sys.setprofile(previous)
    assert not calls
    action = getattr(
        kernels.reflected_multiply_module(), "checked_periodic_radix_window", None
    )
    metrics = None
    if args.mode == "native":
        assert callable(action)
        raw: object = action(encoded, 14, 2, width, pairs, True)
        assert type(raw) is tuple
        packet = cast(tuple[object, ...], raw)
        metrics = list(packet[3:6] + packet[7:])
        scan, checks, skipped = packet[8], packet[9], packet[10]
        assert type(checks) is int
        compact_pairs = 30 if two_phase else 18
        assert packet[5] == (checks if skipped else compact_pairs + checks)
        assert (scan, checks, skipped) == {
            "hit": (19, 5, 3),
            "equation": (19, 5, 0),
            "broken": (27, 12, 3),
            "nonstationary": (27, 12, 0),
            "two_hit": (8, 4, 6),
            "two_broken": (21, 10, 6),
            "two_equation": (8, 4, 0),
        }[args.case]
    else:
        assert not callable(action)
    print(
        json.dumps(
            {
                "mode": args.mode,
                "case": args.case,
                "enabled": args.enabled,
                "first_ns": first_ns,
                "second_ns": second_ns,
                "pair_ns": first_ns + second_ns,
                "calls": reported_calls,
                "unfunded_calls": calls,
                "compact_scalar_pairs": pairs * ((len(digits) + 1) // 2),
                "packet_work": metrics,
            }
        )
    )


if __name__ == "__main__":
    main()

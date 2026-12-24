"""Write bounded finite rail screens as JSON lines for independent review."""

import argparse
import json
from dataclasses import asdict

from devtools.runs import run_reported
from devtools.verification.rail_scanner import (
    compare_shifted,
    period_ladder,
    scan_rails,
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ticks", type=int, required=True)
    parser.add_argument("--max-cut", type=int, required=True)
    parser.add_argument("--max-digit-ops", type=int, required=True)
    parser.add_argument("--max-trace-bytes", type=int, required=True)
    parser.add_argument("--max-comparisons", type=int, required=True)
    parser.add_argument("--period", type=int, action="append", default=[])
    args = parser.parse_args()
    if args.ticks < 0 or args.max_cut < 1 or args.max_comparisons < 0:
        parser.error(
            "ticks and comparison budget must be nonnegative, and max-cut positive"
        )
    if any(period <= 0 for period in args.period):
        parser.error("periods must be positive")
    comparisons = args.max_cut * (args.ticks + 1) * (8 + 6 * len(args.period))
    if comparisons > args.max_comparisons:
        parser.error("screen exceeds comparison budget")
    cuts = tuple(range(1, args.max_cut + 2))
    scans = {
        seed: scan_rails(
            seed,
            args.ticks,
            cuts,
            max_digit_ops=args.max_digit_ops,
            max_trace_bytes=args.max_trace_bytes,
        )
        for seed in (1, 12, 37)
    }
    print(
        json.dumps(
            {
                "kind": "metadata",
                "ticks": args.ticks,
                "max_cut": args.max_cut,
                "digit_ops": {seed: scan.digit_ops for seed, scan in scans.items()},
                "scope": "finite physical rows only",
            }
        )
    )
    for cut in range(1, args.max_cut + 1):
        comparisons = {
            f"seed{seed}_{rail}_{shift:+d}": asdict(
                compare_shifted(
                    scans[seed],
                    scans[1],
                    cut,
                    cut + 1,
                    shift,
                    rail_left=rail,
                    rail_right=rail,
                )
            )
            for seed in (12, 37)
            for rail in ("near", "far")
            for shift in (-844, 844)
        }
        ladders = {
            f"seed{seed}_{rail}": [
                asdict(item)
                for item in period_ladder(scans[seed], cut, rail, tuple(args.period))
            ]
            for seed in (1, 12, 37)
            for rail in ("near", "far")
        }
        print(
            json.dumps(
                {
                    "kind": "cut",
                    "cut": cut,
                    "comparisons": comparisons,
                    "period_ladders": ladders,
                }
            )
        )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

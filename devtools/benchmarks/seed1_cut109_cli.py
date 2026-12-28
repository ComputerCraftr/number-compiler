"""Compare fresh installed CLI processes for the even-tick cut-109 query.

Pass two installed Python interpreters. Output packets must agree exactly.
Use an idle host and alternate both revisions to limit ordering bias.
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

from devtools.checks.guard_output import python_argv
from devtools.runs import run_reported


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("interpreters", nargs=2, type=Path)
    parser.add_argument("--samples", type=int, default=21)
    parser.add_argument("--tick", type=int, default=2224)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument(
        "--width", type=int, required=True, help="exact physical row width at tick"
    )
    parser.add_argument("--max-state-bits", type=int, default=32768)
    args = parser.parse_args()
    if (
        args.max_state_bits < 1
        or args.samples < 1
        or args.tick < 0
        or args.tick % 2
        or args.count < 1
        or args.width < 108 + args.count
    ):
        parser.error(
            "samples and count must be positive, tick must be nonnegative and even, and width must cover the cut"
        )
    elapsed: list[list[int]] = [[], []]
    expected: object | None = None
    with tempfile.TemporaryDirectory(prefix="cut109-probe-") as directory:
        for sample in range(args.samples):
            for index in (sample % 2, 1 - sample % 2):
                command = python_argv(
                    "isolated",
                    "-m",
                    "number_compiler",
                    "2rev10",
                    "--seed",
                    "1",
                    "--nth",
                    str(args.tick),
                    "--max-state-bits",
                    str(args.max_state_bits),
                    "--no-value",
                    "--info",
                    "spatial.digit-band",
                    "--spatial-band-start",
                    str(args.width - 108 - args.count),
                    "--spatial-band-count",
                    str(args.count),
                    "--format",
                    "json",
                    executable=str(args.interpreters[index]),
                )
                start = time.perf_counter_ns()
                result = subprocess.run(
                    command,
                    cwd=directory,
                    env={
                        **os.environ,
                        "NUMBER_COMPILER_ENABLE_SEED1_CUT109": str(index),
                    },
                    capture_output=True,
                    text=True,
                    check=True,
                    timeout=60,
                )
                elapsed[index].append(time.perf_counter_ns() - start)
                packet = json.loads(result.stdout)
                # Metrics and timing fields may differ between revisions. The
                # complete requested band and its coordinate must agree.
                observed = packet["info"]["spatial.digit-band"]
                if expected is None:
                    expected = observed
                elif observed != expected:
                    raise RuntimeError(f"band mismatch: {observed!r} != {expected!r}")
    print(
        json.dumps(
            {
                "band": expected,
                "nanoseconds": elapsed,
                "median_nanoseconds": [statistics.median(x) for x in elapsed],
            }
        )
    )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

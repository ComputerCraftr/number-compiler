"""Check that the strip flag leaves default installed CLI dispatch unchanged."""

import argparse
import json
import os
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

from devtools.checks.guard_output import python_argv


def measure(
    python: Path, multiplier: int, ticks: int, samples: int
) -> dict[str, object]:
    seed = "19673482"
    digits = seed
    for _ in range(ticks):
        digits = str(multiplier * int(digits[::-1]))
    args = [
        f"{multiplier}rev10",
        "--seed",
        seed,
        "--nth",
        str(ticks),
        "--max-state-bits",
        "32768",
        "--format",
        "json",
    ]
    fixture = (
        Path(__file__).resolve().parents[2]
        / "tests/validation/reversal/installed_side6_fixture.py"
    )
    elapsed: list[list[int]] = [[], []]
    work: list[list[int]] = []
    with tempfile.TemporaryDirectory() as directory:
        for sample in range(samples + 1):
            for flag in (0, 1) if sample % 2 == 0 else (1, 0):
                env = {**os.environ, "NUMBER_COMPILER_ENABLE_ZERO_STRIP": str(flag)}
                command = (
                    python_argv("isolated", str(fixture), executable=str(python))
                    if sample == 0
                    else [str(python.with_name("number-compiler"))]
                )
                start = time.perf_counter_ns()
                result = subprocess.run(
                    [*command, *args],
                    cwd=directory,
                    env=env,
                    check=True,
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                duration = time.perf_counter_ns() - start
                if json.loads(result.stdout)["value"] != digits:
                    raise RuntimeError("literal endpoint mismatch")
                if sample:
                    elapsed[flag].append(duration)
                else:
                    counts = json.loads(
                        result.stderr.rsplit("ZERO_STRIP_RECEIPTS ", 1)[1]
                    )
                    if not counts or any(counts):
                        raise RuntimeError(f"unexpected reset work {counts}")
                    work.append(counts)
    return {
        "multiplier": multiplier,
        "ticks": ticks,
        "seed": seed,
        "reset_receipts": work,
        "cold_ns": elapsed,
        "median_ns": [statistics.median(row) for row in elapsed],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("python", type=Path)
    parser.add_argument("--samples", type=int, default=21)
    args = parser.parse_args()
    if args.samples <= 0:
        parser.error("samples must be positive")
    for m, t in ((2, 4096), (5, 1024)):
        print(
            json.dumps(measure(args.python.absolute(), m, t, args.samples)), flush=True
        )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

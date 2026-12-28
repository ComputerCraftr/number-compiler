"""Compare fresh CLI processes from two isolated installed wheels."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import statistics
import subprocess
import tempfile
from pathlib import Path
from time import perf_counter

from devtools.checks.guard_output import python_argv
from devtools.checks.installed_environment import installed_environment

CASES = {
    "families": ["--list-families"],
    "prime": ["prime", "--nth", "1000", "--format", "json"],
    "prime-start": ["prime", "--nth", "0", "--start", "10000", "--format", "json"],
    "reverse-add": ["reverse-add", "--seed", "196", "--nth", "8", "--format", "json"],
    "collatz": ["collatz", "--nth", "64", "--seed", "27", "--format", "json"],
    "antihydra": [
        "antihydra",
        "--nth",
        "512",
        "--info",
        "safety.ledger",
        "--info",
        "temporal.clock",
        "--format",
        "json",
    ],
    "fermat": [
        "fermat",
        "--nth",
        "0",
        "--no-value",
        "--info",
        "number-theory.primality",
        "--format",
        "json",
    ],
    "mersenne": [
        "mersenne",
        "--nth",
        "11",
        "--no-value",
        "--info",
        "number-theory.factor",
        "--format",
        "json",
    ],
}


def install_wheel(wheel: Path, directory: Path, environment: dict[str, str]) -> Path:
    subprocess.run(
        python_argv("source", "-m", "venv", "--without-pip", str(directory)),
        check=True,
        env=environment,
        capture_output=True,
    )
    python = directory / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    subprocess.run(
        python_argv(
            "source",
            "-m",
            "pip",
            "--python",
            str(python),
            "install",
            "--no-compile",
            "--no-deps",
            "--no-index",
            str(wheel),
        ),
        check=True,
        env=environment,
        capture_output=True,
    )
    return python


def _semantic(stdout: str, name: str) -> object:
    if name == "families":
        return stdout
    packet = json.loads(stdout)
    information = {
        kind: value.get(
            "value",
            {
                key: value.get(key)
                for key in ("status", "factor_witness", "factor_expression")
            },
        )
        for kind, value in packet["info"].items()
    }
    return {key: value for key, value in packet.items() if key != "info"}, information


def compare(
    baseline: Path, candidate: Path, *, samples: int = 3, cases: list[str] | None = None
) -> dict[str, object]:
    if not 1 <= samples <= 5:
        raise ValueError("samples must be 1..5")
    environment = installed_environment()
    environment.pop("MYPYPATH", None)
    rows: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="number-compiler-cli-timing-") as temporary:
        work = Path(temporary)
        interpreters = {
            "baseline": install_wheel(
                baseline.resolve(strict=True), work / "baseline", environment
            ),
            "candidate": install_wheel(
                candidate.resolve(strict=True), work / "candidate", environment
            ),
        }
        for name in dict.fromkeys(CASES if cases is None else cases):
            arguments = CASES[name]
            values: list[object] = []
            measurements: dict[str, list[float]] = {label: [] for label in interpreters}
            for trial in range(samples):
                # Pair each baseline/candidate trial and alternate ordering to
                # avoid assigning all filesystem/host drift to the candidate.
                labels = tuple(interpreters)
                if trial % 2:
                    labels = tuple(reversed(labels))
                for label in labels:
                    python = interpreters[label]
                    started = perf_counter()
                    completed = subprocess.run(
                        python_argv(
                            "isolated",
                            "-m",
                            "number_compiler",
                            *arguments,
                            executable=str(python),
                        ),
                        cwd=work,
                        env=environment,
                        capture_output=True,
                        text=True,
                        check=True,
                    )
                    measurements[label].append(perf_counter() - started)
                    if completed.stderr:
                        raise AssertionError(completed.stderr)
                    values.append(_semantic(completed.stdout, name))
            if any(value != values[0] for value in values):
                raise AssertionError(f"installed semantic mismatch: {name}")
            before = statistics.median(measurements["baseline"])
            after = statistics.median(measurements["candidate"])
            rows.append(
                {
                    "case": name,
                    "arguments": arguments,
                    "seconds": measurements,
                    "baseline_median_seconds": before,
                    "candidate_median_seconds": after,
                    "speedup": before / after,
                    "semantic_match": True,
                }
            )
    return {
        "scope": "fresh processes with normal filesystem caches; imports and requested execution included",
        "trial_order": "paired baseline/candidate, alternating first interpreter",
        "baseline_sha256": hashlib.sha256(baseline.read_bytes()).hexdigest(),
        "candidate_sha256": hashlib.sha256(candidate.read_bytes()).hexdigest(),
        "samples_per_case_and_wheel": samples,
        "rows": rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument(
        "--case",
        choices=tuple(CASES),
        action="append",
        dest="cases",
        help="select cases to keep each batch within the process guard",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            compare(
                args.baseline, args.candidate, samples=args.samples, cases=args.cases
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

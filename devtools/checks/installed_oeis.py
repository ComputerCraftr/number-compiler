"""Installed CLI checks against checksum-pinned finite OEIS references."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

from devtools.paths import repository_root


def oeis_installed_reference_cases(
    comma_cases: tuple[tuple[int, int], ...],
) -> dict[str, tuple[tuple[int, int], ...]]:
    """Select checksum-verified offline rows for installed command controls."""
    from tests.support.oeis import oeis_rows

    selected = {
        "A000040": (1, 2, 10, 100),
        "A000215": (0, 1, 4, 8),
        "A000225": (0, 1, 2, 31),
        "A000351": (0, 1, 3, 13, 27, 40),
        "A000720": (1, 2, 10, 100, 100000),
        "A006577": (1, 2, 3, 27, 63, 64),
        "A006960": (0, 1, 5, 20),
        "A008884": (0, 1, 63, 111),
        "A036447": (0, 1, 4, 8, 16),
        "A045539": (0, 1, 4, 8, 16),
        "A386792": (*range(11), 16),
        "A400003": (1, 2, 3, 314),
    }
    cases: dict[str, tuple[tuple[int, int], ...]] = {}
    for sequence, indices in selected.items():
        rows = dict(oeis_rows(sequence))
        cases[sequence] = tuple((index, rows[index]) for index in indices)
    cases["A367620"] = comma_cases
    return cases


def verify_installed_oeis(
    python: Path,
    environment_root: Path,
    work: Path,
    process_environment: dict[str, str],
    oeis_cases: dict[str, tuple[tuple[int, int], ...]],
) -> None:
    """Run exact fixture and entry point checks against an installed wheel."""
    oeis_fixture = subprocess.run(
        [
            str(python),
            "-B",
            "-I",
            str(
                repository_root()
                / "tests/validation/runtime/oeis_cli_installed_fixture.py"
            ),
        ],
        input=json.dumps(oeis_cases),
        cwd=work,
        env=process_environment,
        check=True,
        capture_output=True,
        text=True,
    )
    if json.loads(oeis_fixture.stdout)["sequences"] != len(oeis_cases):
        raise ValueError("installed OEIS fixture missed a registered reference")
    console = environment_root / (
        "Scripts/number-compiler.exe" if os.name == "nt" else "bin/number-compiler"
    )
    for command, expected in (
        (
            [str(python), "-B", "-I", "-m", "number_compiler", "A000040", "--nth", "1"],
            "2",
        ),
        ([str(console), "a000225", "--nth", "0"], "0"),
        ([str(console), "A006577", "--nth", "27", "--info", "metrics"], "111"),
        (
            [str(python), "-B", "-I", "-m", "number_compiler", "a006577", "--nth", "1"],
            "0",
        ),
        ([str(console), "a000351", "--nth", "0"], "1"),
        (
            [
                str(python),
                "-B",
                "-I",
                "-m",
                "number_compiler",
                "A000351",
                "--nth",
                "3",
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            "125",
        ),
    ):
        output = subprocess.run(
            command,
            cwd=work,
            env=process_environment,
            check=True,
            capture_output=True,
            text=True,
        )
        if "--format" in command:
            packet = json.loads(output.stdout)
            observed = packet["value"]
            source_work = packet["info"]["metrics"]["source_work"]
            if source_work["mahler_cf_direct_row_issuances"] != 1:
                raise ValueError("installed A000351 omitted source row issuance")
        else:
            observed = output.stdout.strip()
            if "--info" in command:
                source_work = json.loads(output.stderr)["metrics"]["source_work"]
                if source_work["collatz_first_hit_physical_ticks"] != int(expected):
                    raise ValueError("installed A006577 misreported first-hit work")
        if observed != expected:
            raise ValueError(f"installed OEIS entry point returned {output.stdout!r}")

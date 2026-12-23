"""Build the canonical pytest invocation for serial runs and plan workers."""

from __future__ import annotations

import sys
from pathlib import Path

from devtools.checks.validation_policy import PYTHON_TEST_SECONDS

UNIT_MARK = "not validation and not exhaustive"
SOURCE_UNIT_MARK = f"({UNIT_MARK}) and not requires_native"
EXHAUSTIVE_MARK = "exhaustive"
RELEASE_MARK = "not explicit_exhaustive"
VALIDATION_MARK = f"({RELEASE_MARK}) and (validation or exhaustive)"


def pytest_command(
    output_directory: Path,
    suite: str,
    selectors: tuple[str, ...],
    mark: str,
    *,
    profile: bool = False,
) -> tuple[str, ...]:
    xml = output_directory / f"{suite}.xml"
    timing = output_directory / f"{suite}.phases.jsonl"
    command = [
        sys.executable,
        "-m",
        "pytest",
        "-p",
        "pytest_timeout",
        "-p",
        "devtools.checks.pytest_policy",
        "-p",
        "devtools.benchmarks.pytest_timing",
        "--timeout",
        str(PYTHON_TEST_SECONDS),
        "--timeout-method",
        "thread",
        "--timeout-disable-debugger-detection",
        "--timing-output",
        str(timing),
        "-q",
        "--tb=short",
        "--strict-markers",
        "-o",
        "addopts=",
    ]
    if mark:
        command.extend(("-m", mark))
    if profile:
        command.extend(("--profile-output", str(output_directory / f"{suite}.pstats")))
    if (
        suite in ("unit", "source-unit")
        and selectors == ("tests",)
        and mark in (UNIT_MARK, SOURCE_UNIT_MARK)
    ):
        # The validation tree is already excluded by the unit marker filter.
        # Avoid importing and collecting it.
        command.extend(("--ignore", "tests/validation"))
    command.extend((*selectors, f"--junitxml={xml}"))
    return tuple(command)

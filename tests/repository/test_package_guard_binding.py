"""A package report alone cannot establish a successful retained build."""

import sys
from pathlib import Path

import pytest

from devtools.checks.release_lane_evidence import validate_package_guard
from devtools.checks.validation_policy import (
    POLICY_VERSION,
    PYTHON_MEMORY_BYTES,
    PYTHON_TEST_SECONDS,
)


def test_package_guard_requires_exact_source_command_and_retirement(
    tmp_path: Path,
) -> None:
    source = {"git_dirty": False, "git_commit": "current", "git_tree": "tree"}
    step: dict[str, object] = {
        "name": "package-native",
        "command": [
            sys.executable,
            "-m",
            "devtools.checks.package_release",
            "--all-native-extensions",
            "--retain-installation",
            "--output-dir",
            str(tmp_path / "package-native"),
        ],
        "policy_version": POLICY_VERSION,
        "timeout_seconds": PYTHON_TEST_SECONDS,
        "memory_bytes": PYTHON_MEMORY_BYTES,
        "evidence_mode": "acceptance",
        "outcome": "completed",
        "process_outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
        "git_state_stable_for_mode": True,
        "git_revision_stable": True,
        "git_source_before": source,
        "git_source_after": source,
    }
    validate_package_guard(tmp_path, "native", step, source)
    for field in step:
        with pytest.raises(ValueError, match="build guard"):
            validate_package_guard(tmp_path, "native", {**step, field: None}, source)
    with pytest.raises(ValueError, match="build guard"):
        validate_package_guard(tmp_path, "pure", step, source)
    for key, value in (
        ("process_outcome", "timeout"),
        ("cleanup_confirmed", False),
        ("child_returncode", False),
        ("git_source_after", {"git_commit": "old"}),
    ):
        with pytest.raises(ValueError, match="build guard"):
            validate_package_guard(tmp_path, "native", {**step, key: value}, source)

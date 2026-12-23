"""The source unit gate covers collection and cannot authorize a narrowed run."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from devtools.checks.bounded_release_evidence import validate_source_unit
from devtools.checks.pytest_commands import SOURCE_UNIT_MARK, pytest_command


def test_source_unit_command_keeps_unit_partition(tmp_path: Path) -> None:
    command = pytest_command(tmp_path, "source-unit", ("tests",), SOURCE_UNIT_MARK)
    assert command[command.index("-m", command.index("pytest")) + 1] == SOURCE_UNIT_MARK
    assert command[command.index("--ignore") + 1] == "tests/validation"
    assert "--collect-only" not in command


def test_source_unit_refuses_timeout_and_narrowed_request(tmp_path: Path) -> None:
    request = tmp_path / "source-unit-request.json"
    data = {
        "suite": "source-unit",
        "workers": 2,
        "selectors": ["tests"],
        "mark": SOURCE_UNIT_MARK,
    }
    request.write_text(json.dumps(data))
    guard = {
        "outcome": "completed",
        "cleanup_confirmed": True,
        "timeout_seconds": 300,
        "elapsed_seconds": 299,
    }
    for bad in (
        {**guard, "elapsed_seconds": 300},
        {**guard, "cleanup_confirmed": False},
        {**guard, "outcome": "timeout"},
        {**guard, "timeout_seconds": 301},
    ):
        with pytest.raises(ValueError, match="source unit gate"):
            validate_source_unit(tmp_path, tmp_path, bad, 2)
    request.write_text(json.dumps({**data, "selectors": ["tests/api"]}))
    with pytest.raises(ValueError, match="source unit gate"):
        validate_source_unit(tmp_path, tmp_path, guard, 2)

"""Public family queries do not admit compatibility or proof executors."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path


def test_public_family_queries_leave_proof_and_legacy_executors_unloaded() -> None:
    program = (
        Path(__file__).resolve().parents[2]
        / "tests/support/subprocess_probes/public_family_queries_leave_proof_and_legacy_executors_unloaded.py"
    )
    completed = subprocess.run(
        [sys.executable, str(program)],
        check=True,
        capture_output=True,
        text=True,
    )
    result = json.loads(completed.stdout)
    assert result["loaded"] == []
    assert result["rejected"] == []


def test_composed_effect_requires_an_explicit_developer_import() -> None:
    program = (
        Path(__file__).resolve().parents[2]
        / "tests/support/subprocess_probes/composed_effect_requires_an_explicit_developer_import.py"
    )
    completed = subprocess.run(
        [sys.executable, str(program)], check=True, capture_output=True, text=True
    )
    assert json.loads(completed.stdout) == [False, False, "ComposedBlockEffect", True]

"""Public family queries do not admit compatibility or proof executors."""

from __future__ import annotations

import json
import subprocess
import sys


def test_public_family_queries_leave_proof_and_legacy_executors_unloaded() -> None:
    program = "tests.support.subprocess_probes.public_family_queries_leave_proof_and_legacy_executors_unloaded"
    completed = subprocess.run(
        [sys.executable, "-m", program],
        check=True,
        capture_output=True,
        text=True,
    )
    result = json.loads(completed.stdout)
    assert result["loaded"] == []
    assert result["rejected"] == []


def test_composed_effect_requires_an_explicit_developer_import() -> None:
    program = "tests.support.subprocess_probes.composed_effect_requires_an_explicit_developer_import"
    completed = subprocess.run(
        [sys.executable, "-m", program], check=True, capture_output=True, text=True
    )
    assert json.loads(completed.stdout) == [False, False, "ComposedBlockEffect", True]

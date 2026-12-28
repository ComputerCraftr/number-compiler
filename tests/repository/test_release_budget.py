"""A scheduler pause cannot buy a fresh source admission window."""

from __future__ import annotations

import json
import os
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest

from devtools.checks import native_quality_stages, release, release_budget
from devtools.checks.bounded_release_evidence import check_unit_coverage
from devtools.checks.process_guard import DEADLINE_ENV
from devtools.runs import EvidenceRun
from tests.support.quality_config import stub_quality_admission


def test_unit_crosses_outer_deadline_before_native(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    clock = [1000.0]
    events: list[str] = []
    records: list[object] = []
    run = cast(
        EvidenceRun,
        SimpleNamespace(root=tmp_path, path=tmp_path, record=records.append),
    )

    def now() -> float:
        return clock[0]

    def violations(_root: Path) -> list[str]:
        return []

    def execute(_run: object, name: str, *_args: object, **_kwargs: object) -> bool:
        events.append(name)
        if name == "policy":
            clock[0] += 8
        return True

    def handoff(name: str) -> None:
        if name == "mypy":
            clock[0] += 225
        assert float(os.environ[DEADLINE_ENV]) == 1720

    def typing(*_args: object, **_kwargs: object) -> bool:
        clock[0] += 200
        handoff("last-batch")
        return True

    def unit() -> bool:
        assert float(os.environ[DEADLINE_ENV]) == 1720
        clock[0] += 288
        events.append("unit-retired")
        return True

    def native(*_args: object, **_kwargs: object) -> bool:
        pytest.fail("native stage admitted over deadline")

    time = SimpleNamespace(monotonic=now)
    monkeypatch.setattr(release_budget, "time", time)
    monkeypatch.setattr(release, "time", time)
    stub_quality_admission(monkeypatch)
    monkeypatch.setattr(release, "python_toolchain_violations", violations)
    monkeypatch.setattr(release, "execute", execute)
    monkeypatch.setattr(release, "run_pyright_quality", typing)
    monkeypatch.setattr(native_quality_stages, "native_quality_stages", native)
    monkeypatch.setenv(DEADLINE_ENV, "2000")
    with pytest.raises(TimeoutError, match="wall budget"):
        release.quality(run, source_unit=unit, on_turn=handoff)
    assert events[-1] == "unit-retired" and "package" not in events
    assert os.environ[DEADLINE_ENV] == "2000"
    with pytest.raises(TimeoutError, match="before admission"):
        release.quality(run, started=1000, source_unit=unit)
    assert events[-1] == "unit-retired"


def test_native_exceptions_must_explain_every_installed_unit(tmp_path: Path) -> None:
    folder = tmp_path / "unit-workers/collection"
    folder.mkdir(parents=True)
    (folder / "nodes.json").write_text(
        json.dumps(
            [
                ["tests/test_sample.py::source", False],
                ["tests/test_sample.py::native", True],
            ]
        )
    )
    native = folder / "requires-native.json"
    native.write_text(json.dumps(["tests/test_sample.py::native"]))
    assert check_unit_coverage(tmp_path, {"tests/test_sample.py::source"}) == native
    for wrong in (
        [],
        ["tests/test_sample.py::native", "tests/test_sample.py::native"],
        ["missing"],
        ["tests/test_sample.py::source"],
    ):
        native.write_text(json.dumps(wrong))
        with pytest.raises(ValueError, match="installed units"):
            check_unit_coverage(tmp_path, {"tests/test_sample.py::source"})


def test_admission_receipt_rejects_late_or_reordered_stages() -> None:
    names = (
        "quality-worker-outcomes",
        "policy",
        "pyright-bundled-verify",
        "mypy",
        "pyright-coverage",
        "source-unit",
        "source-unit-evidence",
        "source-admission",
        "native-quality-0",
        "native-quality-coverage",
        "pre-wheel-budget",
        "package",
    )
    rows: list[dict[str, object]] = [
        {"name": name, "outcome": "completed"} for name in names
    ]
    rows[7].update(limit_seconds=300, wall_seconds=288)
    rows[10].update(limit_seconds=720, wall_seconds=713)
    release_budget.verify_admission(rows)
    with pytest.raises(ValueError, match="order"):
        release_budget.verify_admission(rows[::-1])
    with pytest.raises(ValueError, match="missing"):
        release_budget.verify_admission(rows[1:])
    rows[10]["wall_seconds"] = 720
    with pytest.raises(ValueError, match="deadline"):
        release_budget.verify_admission(rows)

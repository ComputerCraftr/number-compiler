"""Offline resumption refuses unsealed artifacts and never skips plan rows."""

import json
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest

from devtools.checks import pytest_resume_runner as runner
from devtools.checks.pytest_plan import Shard, read_nodes
from devtools.checks.pytest_resume_plan import bounded_shards
from devtools.checks.pytest_shard_completion import CoverageReport
from devtools.checks.pytest_shard_origin import OriginContext


def _fake_owners(
    root: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[OriginContext, list[str]]:
    run = root / "run"
    run.mkdir()
    context = cast(OriginContext, SimpleNamespace(repository=root, run_root=run))
    calls: list[str] = []

    def collect(_context: OriginContext, attempt: Path, **_kwargs: object) -> None:
        calls.append("collection")
        attempt.mkdir()
        (attempt / "nodes.json").write_text(
            json.dumps([["tests/a.py::test_a", False], ["tests/b.py::test_b", False]])
        )
        (attempt / "seal").write_text("valid")

    def verify_collection(_context: OriginContext, path: Path) -> None:
        if not (path.parent / "seal").is_file():
            raise ValueError("unsealed collection")

    def issue_plan(_context: OriginContext, _collection: Path, path: Path) -> None:
        path.with_suffix(".seal").write_text("valid")

    def verify_plan(
        _context: OriginContext, collection: Path, path: Path
    ) -> tuple[Shard, ...]:
        if not path.with_suffix(".seal").is_file():
            raise ValueError("unsealed plan")
        data = json.loads(path.read_text())
        return bounded_shards(read_nodes(collection), data["weights"])

    def execute(
        _context: OriginContext, attempt: Path, shard: Shard, **_kwargs: object
    ) -> None:
        calls.append(shard.name)
        attempt.mkdir()
        (attempt / "seal").write_text(shard.name)

    def verify_shard(_context: OriginContext, attempt: Path, shard: Shard) -> None:
        if (
            not (attempt / "seal").is_file()
            or (attempt / "seal").read_text() != shard.name
        ):
            raise ValueError("unsealed attempt")

    def merge(*_args: object, **_kwargs: object) -> CoverageReport:
        return CoverageReport(2, 2, "collection", "report")

    monkeypatch.setattr(runner, "run_collection_with_origin", collect)
    monkeypatch.setattr(runner, "verify_collection_origin", verify_collection)
    monkeypatch.setattr(runner, "issue_plan_origin", issue_plan)
    monkeypatch.setattr(runner, "verify_plan_origin", verify_plan)
    monkeypatch.setattr(runner, "run_shard_with_origin", execute)
    monkeypatch.setattr(runner, "verify_shard_origin", verify_shard)
    monkeypatch.setattr(runner, "validate_and_merge", merge)
    return context, calls


def test_resume_reuses_only_sealed_collection_and_complete_shards(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    context, calls = _fake_owners(tmp_path, monkeypatch)
    weights = {"tests/a.py::test_a": 80_000_000, "tests/b.py::test_b": 80_000_000}
    turns: list[str] = []
    runner.run_resumable_coverage(
        context, environment={}, weights=weights, on_turn=turns.append
    )
    assert calls == ["collection", "worker-0001", "worker-0002"]
    assert turns == calls
    calls.clear()
    runner.run_resumable_coverage(
        context, environment={}, weights=weights, on_turn=turns.append
    )
    assert calls == []
    with pytest.raises(ValueError, match="weights differ"):
        runner.run_resumable_coverage(context, environment={}, weights={})


def test_resume_rejects_unsealed_attempt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    context, calls = _fake_owners(tmp_path, monkeypatch)
    weights = {"tests/a.py::test_a": 80_000_000, "tests/b.py::test_b": 80_000_000}

    def stop(_name: str) -> None:
        raise RuntimeError("coordinator stopped")

    with pytest.raises(RuntimeError, match="stopped"):
        runner.run_resumable_coverage(
            context, environment={}, weights=weights, on_turn=stop
        )
    (context.run_root / "worker-0001-attempt").mkdir()
    with pytest.raises(ValueError, match="unsealed attempt"):
        runner.run_resumable_coverage(context, environment={}, weights=weights)
    assert calls == ["collection"]


def test_real_origin_and_coverage_resume_with_guard_double(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import pytest_resume_execution as execution
    from tests.repository import test_pytest_shard_origin
    from tests.support.private_attributes import private_test_attribute

    fixture = cast(
        Callable[[Path, pytest.MonkeyPatch], tuple[OriginContext, dict[str, str]]],
        private_test_attribute(test_pytest_shard_origin, "_fixture"),
    )
    guard = cast(
        Callable[[pytest.MonkeyPatch], None],
        private_test_attribute(test_pytest_shard_origin, "_guard"),
    )
    node = test_pytest_shard_origin.NODE
    context, environment = fixture(tmp_path, monkeypatch)
    guard(monkeypatch)
    output, report = runner.run_resumable_coverage(
        context, environment=environment, weights={node: 1}
    )
    assert output.is_file()
    assert 'name="bounded-shard-coverage"' in output.read_text()
    assert report.tests == 1 and report.shards == 1

    def unexpected(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("resumption reran a sealed guard")

    monkeypatch.setattr(execution, "run_guarded", unexpected)
    second, replayed = runner.run_resumable_coverage(
        context, environment=environment, weights={node: 1}
    )
    assert second != output
    assert replayed.collection_sha256 == report.collection_sha256
    assert replayed.tests == report.tests
    (context.run_root / "worker-0001-attempt" / "all.xml").write_text("tampered")
    with pytest.raises(ValueError, match="artifact changed"):
        runner.run_resumable_coverage(
            context, environment=environment, weights={node: 1}
        )

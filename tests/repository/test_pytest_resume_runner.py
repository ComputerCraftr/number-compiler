"""Offline resumption refuses unsealed artifacts and never skips plan rows."""

import json
import tempfile
from collections.abc import Callable, Generator
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest

from devtools.checks import pytest_resume_runner as runner
from devtools.checks.bounded_release_evidence import (
    seal_bounded_release,
    validate_bounded_release,
)
from devtools.checks.pytest_plan import Shard, read_nodes
from devtools.checks.pytest_resume_plan import bounded_shards
from devtools.checks.pytest_shard_completion import CoverageReport
from devtools.checks.pytest_shard_origin import OriginContext


@pytest.fixture
def durable_fixture_path(
    monkeypatch: pytest.MonkeyPatch,
) -> Generator[Path, None, None]:
    from devtools.checks import durable_receipts

    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="shard-", dir=parent) as name:
        root = Path(name)

        def git_listing(*_args: object) -> bytes:
            return f"worktree {root / 'source'}\0".encode()

        monkeypatch.setattr(
            durable_receipts,
            "_git",
            git_listing,
        )
        yield root


def _fake_owners(
    root: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[OriginContext, list[str]]:
    run = root / "run"
    run.mkdir()
    context = cast(
        OriginContext, SimpleNamespace(repository=root, run_root=run, durable=False)
    )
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


def _installed_fixture(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[OriginContext, dict[str, str], str]:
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
    return context, environment, node


def test_real_origin_and_coverage_resume_with_guard_double(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import pytest_resume_execution as execution

    context, environment, node = _installed_fixture(tmp_path, monkeypatch)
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


@pytest.mark.parametrize(
    "mutation", ("none", "tree", "wheel", "kind", "missing", "retirement", "seal")
)
def test_release_seal_checks_source_wheels_and_every_guarded_shard(
    durable_fixture_path: Path, monkeypatch: pytest.MonkeyPatch, mutation: str
) -> None:
    from devtools import git_source as git_source_module
    from devtools import runs
    from devtools.git_source import GitSource
    from tests.repository.test_pytest_shard_origin import SOURCE

    context, environment, node = _installed_fixture(durable_fixture_path, monkeypatch)

    def fixture_source(_root: Path) -> GitSource:
        return SOURCE

    def fixture_versions(_root: Path) -> dict[str, str]:
        return {"python": "fixture"}

    monkeypatch.setattr(git_source_module, "git_source", fixture_source)
    monkeypatch.setattr(runs, "tool_versions", fixture_versions)
    owner = runs.EvidenceRun(
        root=context.repository,
        output_dir=durable_fixture_path / "owner",
        durable_repository=context.repository,
        evidence_mode="acceptance",
    )
    owner.ensure_durable_directory("bounded")
    context = replace(
        context, run_root=owner.path / "bounded", durable=True, durable_run=owner
    )
    runner.run_bounded_attempts(context, environment=environment, weights={node: 1})
    step = seal_bounded_release(context)
    source = dict(context.source)
    wheels = {
        kind: dict(wheel)
        for kind, wheel in zip(("native", "pure"), context.wheels, strict=True)
    }
    if mutation == "tree":
        source["git_tree"] = "c" * 40
    elif mutation == "wheel":
        wheels["native"]["sha256"] = "0" * 64
    elif mutation == "kind":
        wheels["native"], wheels["pure"] = wheels["pure"], wheels["native"]
    elif mutation == "missing":
        (context.run_root / "worker-0001-attempt" / "all.xml").unlink()
    elif mutation == "retirement":
        (context.run_root / "worker-0001-attempt" / "guard.json").write_text("{}")
    elif mutation == "seal":
        (context.run_root / "release-seal.json").write_text("{}")
        with pytest.raises(ValueError):
            seal_bounded_release(context)
    if mutation == "none":
        # A lost caller may leave either publication behind.
        target = context.run_root / "release-seal.json"
        original = target.read_bytes()
        target.unlink()
        assert seal_bounded_release(context) == step
        assert target.read_bytes() == original
        assert seal_bounded_release(context) == step
        checked, _paths = validate_bounded_release(
            context.run_root.parent, step, source, wheels
        )
        assert checked["tests"] == 1
    else:
        with pytest.raises((ValueError, FileNotFoundError)):
            validate_bounded_release(context.run_root.parent, step, source, wheels)
    owner.finish("completed")
    owner.close_durable()


@pytest.mark.parametrize(
    "args", (("--suite", "unit", "--acceptance"), ("--suite", "python"))
)
def test_bounded_option_requires_python_acceptance(args: tuple[str, ...]) -> None:
    from devtools.checks.release_options import release_parser, validate_release_options

    parser = release_parser(None)
    options = parser.parse_args([*args, "--bounded-shards"])
    with pytest.raises(SystemExit):
        validate_release_options(parser, options)


def test_python_acceptance_dispatches_bounded_lane(
    durable_fixture_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import durable_receipts, pytest_installed_turns, release
    from devtools.checks.release_options import release_parser
    from tests.support.git_repositories import commit_fixture

    root = durable_fixture_path / "repo"
    root.mkdir()
    (root / "source.txt").write_text("fixture\n")
    commit_fixture(root)
    store = durable_fixture_path / "store"
    (store / "runs").mkdir(parents=True, mode=0o700)
    store.chmod(0o700)

    def durable_root(_root: Path) -> Path:
        return store

    monkeypatch.setattr(durable_receipts, "durable_receipt_root", durable_root)
    options = release_parser(None).parse_args(
        [
            "--suite",
            "python",
            "--acceptance",
            "--bounded-shards",
            "--output-dir",
            str(store / "runs" / "run"),
        ]
    )
    calls: list[str] = []

    def quality(*_args: object, **_kwargs: object) -> bool:
        calls.append("quality")
        return True

    def bounded(*_args: object, **_kwargs: object) -> bool:
        calls.append("bounded")
        return True

    def aggregate(*_args: object, **_kwargs: object) -> bool:
        raise AssertionError("legacy aggregate was called")

    monkeypatch.setattr(release, "quality", quality)
    monkeypatch.setattr(release, "pytest_suite", aggregate)
    monkeypatch.setattr(pytest_installed_turns, "bounded_python_lane", bounded)
    status, _run = release.run_release(root, root, options, True)
    assert status == 0
    assert calls == ["quality", "bounded"]

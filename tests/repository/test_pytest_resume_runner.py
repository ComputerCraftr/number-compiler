"""Offline resumption refuses unsealed artifacts and never skips plan rows."""

import json
import tempfile
from collections.abc import Callable, Generator
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from typing import cast
from unittest.mock import Mock

import pytest

from devtools.checks import pytest_resume_execution as execution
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
    "mutation",
    (
        "none",
        "tree",
        "wheel",
        "kind",
        "missing",
        "retirement",
        "seal",
        "inputs",
        "unsupported",
    ),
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
    monkeypatch.setattr(
        "devtools.checks.pytest_shard_completion.git_source", fixture_source
    )
    monkeypatch.setattr(runs, "tool_versions", fixture_versions)
    from devtools.checks import shard_reuse_inputs

    monkeypatch.setattr(shard_reuse_inputs, "git_source", fixture_source)
    monkeypatch.setattr(
        shard_reuse_inputs,
        "turn_environment",
        Mock(return_value=execution.turn_environment(context.repository, environment)),
    )
    monkeypatch.setattr(shard_reuse_inputs, "_tree", Mock(return_value=SOURCE.tree))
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
    if mutation == "unsupported":

        def unsupported(*_args: object, **_kwargs: object) -> None:
            raise ValueError("unrepresentable portable inputs")

        monkeypatch.setattr(
            shard_reuse_inputs, "collect_shard_inputs_batch", unsupported
        )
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
    elif mutation == "inputs":
        (context.run_root / "shard-inputs.json").write_text("[]")
    elif mutation == "seal":
        (context.run_root / "release-seal.json").write_text("{}")
        with pytest.raises(ValueError):
            seal_bounded_release(context)
    if mutation in ("none", "unsupported"):
        if mutation == "unsupported":
            checked, _paths = validate_bounded_release(
                context.run_root.parent, step, source, wheels
            )
            assert checked["tests"] == 1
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


def test_forward_shard_reuse_checks_origin_and_inputs(
    durable_fixture_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import hashlib

    from devtools import git_source as git_source_module
    from devtools import runs
    from devtools.checks import release_lane_evidence, shard_reuse_inputs
    from devtools.checks.pytest_shard_origin import verify_plan_origin
    from devtools.checks.release_lane_evidence import artifact_record
    from devtools.git_source import GitSource
    from tests.repository.test_pytest_shard_origin import SOURCE

    context, environment, node = _installed_fixture(durable_fixture_path, monkeypatch)

    def source(_root: Path) -> GitSource:
        return SOURCE

    monkeypatch.setattr(git_source_module, "git_source", source)
    monkeypatch.setattr("devtools.checks.pytest_shard_completion.git_source", source)
    monkeypatch.setattr(shard_reuse_inputs, "git_source", source)
    monkeypatch.setattr(release_lane_evidence, "git_source", source)
    monkeypatch.setattr(
        shard_reuse_inputs,
        "turn_environment",
        Mock(return_value=execution.turn_environment(context.repository, environment)),
    )
    monkeypatch.setattr(shard_reuse_inputs, "_tree", Mock(return_value=SOURCE.tree))
    monkeypatch.setattr(
        shard_reuse_inputs, "same_committed_tree", Mock(return_value=True)
    )
    monkeypatch.setattr(runs, "tool_versions", Mock(return_value={"python": "fixture"}))
    owner = runs.EvidenceRun(
        root=context.repository,
        output_dir=durable_fixture_path / "reuse-owner",
        durable_repository=context.repository,
        evidence_mode="acceptance",
    )
    owner.ensure_durable_directory("bounded")
    context = replace(
        context, run_root=owner.path / "bounded", durable=True, durable_run=owner
    )
    runner.run_bounded_attempts(context, environment=environment, weights={node: 1})
    step = seal_bounded_release(context)
    wheels = {
        kind: dict(wheel)
        for kind, wheel in zip(("native", "pure"), context.wheels, strict=True)
    }
    _report, paths = validate_bounded_release(
        owner.path, step, SOURCE.as_dict(), wheels
    )
    manifest = {
        "git_source_before": SOURCE.as_dict(),
        "git_source_after": SOURCE.as_dict(),
        "git_identity_unchanged": True,
        "acceptance_verified": True,
        "outcome": "completed",
        "evidence_mode": "acceptance",
        "steps": [step],
    }
    manifest_bytes = json.dumps(manifest).encode()
    origin = {
        "schema": 1,
        "lane": "python",
        "run_directory": owner.path.name,
        "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "source": SOURCE.as_dict(),
        "validation": {
            "source": SOURCE.as_dict(),
            "wheels": wheels,
            "artifacts": [artifact_record(owner.path, path) for path in paths],
        },
    }
    store = durable_fixture_path / "origins"
    store.mkdir(mode=0o700)
    origin_path = store / f"{owner.path.name}.json"
    origin_path.write_text(json.dumps(origin))
    origin_path.chmod(0o600)
    monkeypatch.setattr(
        release_lane_evidence, "_origin_store", Mock(return_value=store)
    )
    monkeypatch.setattr(
        release_lane_evidence, "_trusted_run_directory", Mock(return_value=owner.path)
    )
    monkeypatch.setattr(
        release_lane_evidence,
        "_read_manifest",
        Mock(return_value=(manifest_bytes, manifest)),
    )
    monkeypatch.setattr(
        release_lane_evidence,
        "_contract",
        Mock(return_value={"pytest_mode": "bounded"}),
    )
    plan = verify_plan_origin(
        context,
        context.run_root / "collection/nodes.json",
        context.run_root / "plan.json",
    )
    assert (
        shard_reuse_inputs.verify_prior_shard(context, owner.path, plan[0])[
            "reused_from_commit"
        ]
        == SOURCE.commit
    )
    monkeypatch.setattr(
        release_lane_evidence, "_run_store", Mock(return_value=owner.path.parent)
    )
    second = runs.EvidenceRun(
        root=context.repository,
        output_dir=durable_fixture_path / "new-owner",
        durable_repository=context.repository,
        evidence_mode="acceptance",
    )
    second.ensure_durable_directory("bounded")
    next_context = replace(
        context, run_root=second.path / "bounded", durable_run=second
    )
    _shards, attempts = runner.run_bounded_attempts(
        next_context,
        environment=environment,
        weights={node: 1},
        prior_runs=(owner.path,),
    )
    assert attempts == (owner.path / "bounded/worker-0001-attempt",)
    assert not (next_context.run_root / "worker-0001-attempt").exists()
    from devtools.checks import test_run_evidence
    from devtools.checks.test_run_evidence import validate_worker_junit

    current_source = GitSource("c" * 40, SOURCE.tree, SOURCE.object_format, False)
    monkeypatch.setattr(
        test_run_evidence, "git_source", Mock(return_value=current_source)
    )
    original_xml = attempts[0] / "all.xml"
    validate_worker_junit(
        original_xml,
        context.repository,
        (node,),
        execution_mode=plan[0].mode,
        provenance_mode="acceptance",
        verified_source=SOURCE,
    )
    with pytest.raises(ValueError, match="historical source tree differs"):
        validate_worker_junit(
            original_xml,
            context.repository,
            (node,),
            execution_mode=plan[0].mode,
            provenance_mode="acceptance",
            verified_source=GitSource(
                SOURCE.commit, "d" * 40, SOURCE.object_format, False
            ),
        )
    monkeypatch.setattr(test_run_evidence, "git_source", source)
    from devtools.checks.seal_verification import context_payload
    from devtools.checks.seal_verification import verify as verify_child
    from devtools.checks.shard_reuse_inputs import prepare_shard_inputs

    prepare_shard_inputs(next_context)
    child_output = durable_fixture_path / "child-output.xml"
    child = verify_child(context_payload(next_context), child_output)
    assert cast(dict[str, object], child["report"])["tests"] == 1
    next_step = seal_bounded_release(next_context)
    verified, _next_paths = validate_bounded_release(
        second.path, next_step, SOURCE.as_dict(), wheels, repository=context.repository
    )
    assert verified["tests"] == 1
    edge_path = next_context.run_root / "shard-origins/reused-worker-0001.json"
    edge_path.write_text("{}")
    with pytest.raises(ValueError, match="artifact changed"):
        validate_bounded_release(
            second.path,
            next_step,
            SOURCE.as_dict(),
            wheels,
            repository=context.repository,
        )
    second.finish("completed")
    second.close_durable()
    original_origin_data = origin_path.read_bytes()
    altered_origin = dict(origin, manifest_sha256="0" * 64)
    origin_path.write_text(json.dumps(altered_origin))
    third = runs.EvidenceRun(
        root=context.repository,
        output_dir=durable_fixture_path / "fallback-owner",
        durable_repository=context.repository,
        evidence_mode="acceptance",
    )
    third.ensure_durable_directory("bounded")
    fallback_context = replace(
        context, run_root=third.path / "bounded", durable_run=third
    )
    _fallback_shards, fallback = runner.run_bounded_attempts(
        fallback_context,
        environment=environment,
        weights={node: 1},
        prior_runs=(owner.path,),
    )
    assert fallback == (fallback_context.run_root / "worker-0001-attempt",)
    assert not (
        fallback_context.run_root / "shard-origins/reused-worker-0001.json"
    ).exists()
    third.finish("completed")
    third.close_durable()
    origin_path.write_bytes(original_origin_data)
    reuse_origin = shard_reuse_inputs.issue_reused_shard_origin(
        context, owner.path, plan[0]
    )
    assert (
        shard_reuse_inputs.verify_reused_shard_origin(context, reuse_origin, plan[0])[
            "reused_from_commit"
        ]
        == SOURCE.commit
    )
    original_prior_origin = origin_path.read_bytes()
    origin_path.write_bytes(original_prior_origin + b" ")
    with pytest.raises(ValueError, match="prior origin"):
        shard_reuse_inputs.verify_reused_shard_origin(context, reuse_origin, plan[0])
    origin_path.write_bytes(original_prior_origin)
    changed = replace(context, base_environment_digest="f" * 64)
    with pytest.raises(
        ValueError, match="context or attempt|inputs differ|environment changed"
    ):
        shard_reuse_inputs.verify_prior_shard(changed, owner.path, plan[0])
    inputs_path = context.run_root / "shard-inputs.json"
    original_inputs = inputs_path.read_bytes()
    inputs_path.write_text("[]")
    with pytest.raises(ValueError, match="artifact changed"):
        shard_reuse_inputs.verify_prior_shard(context, owner.path, plan[0])
    inputs_path.write_bytes(original_inputs)
    # Restoring bytes cannot restore original inode timestamps. Rebind the
    # fixture origin just as a newly issued original record would be bound.
    cast(dict[str, object], origin["validation"])["artifacts"] = [
        artifact_record(owner.path, path) for path in paths
    ]
    origin_path.write_text(json.dumps(origin))
    old = origin_path.read_text()
    origin["manifest_sha256"] = "0" * 64
    origin_path.write_text(json.dumps(origin))
    assert (
        shard_reuse_inputs.try_issue_reused_shard_origin(context, owner.path, plan[0])
        is None
    )
    with pytest.raises(ValueError, match="origin"):
        shard_reuse_inputs.verify_prior_shard(context, owner.path, plan[0])
    origin_path.write_text(old)
    monkeypatch.setattr(
        shard_reuse_inputs, "same_committed_tree", Mock(return_value=False)
    )
    with pytest.raises(ValueError, match="source"):
        shard_reuse_inputs.verify_prior_shard(context, owner.path, plan[0])
    owner.finish("completed")
    owner.close_durable()


def test_reuse_option_requires_bounded_lane() -> None:
    from devtools.checks.release_options import release_parser, validate_release_options

    parser = release_parser("fixture")
    options = parser.parse_args(["--suite", "unit", "--reuse-python", "/some/run"])
    with pytest.raises(SystemExit):
        validate_release_options(parser, options)

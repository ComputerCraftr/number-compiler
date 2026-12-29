"""Individual shard origins fail closed on stale or unretired evidence."""

from __future__ import annotations

import json
import os
import sysconfig
import xml.etree.ElementTree as ET
from collections.abc import Callable, Mapping
from dataclasses import replace
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.checks import pytest_resume_execution as execution
from devtools.checks import pytest_shard_origin as origin
from devtools.checks.durable_receipts import AnchoredRun
from devtools.checks.guard_output import GuardResult
from devtools.checks.host_platform import host_platform
from devtools.checks.pytest_plan import Shard
from devtools.checks.pytest_resume_plan import bounded_shards
from devtools.checks.test_run_evidence import (
    EXECUTION_MODE,
    GIT_COMMIT_AFTER,
    GIT_COMMIT_BEFORE,
    GIT_DIRTY_AFTER,
    GIT_DIRTY_BEFORE,
    GIT_OBJECT_FORMAT_AFTER,
    GIT_OBJECT_FORMAT_BEFORE,
    GIT_TREE_AFTER,
    GIT_TREE_BEFORE,
    HOST_CAPABILITIES,
    MANIFEST,
    NODE_ID,
    PROVENANCE_MODE,
)
from devtools.checks.validation_policy import PYTHON_MEMORY_BYTES
from devtools.git_source import GitSource, PreserveAcceptanceCheckoutError
from devtools.runs import EvidenceRun
from number_compiler.kernels._native_build import EXTENSION_FLAGS
from tests.repository.test_installed_contents import write_installed_fixture
from tests.support.private_attributes import private_test_attribute

NODE = "tests/a.py::test_one"
SOURCE = GitSource("a" * 40, "b" * 40, "sha1", False)


def _fixture(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[origin.OriginContext, dict[str, str]]:
    repo, run = tmp_path / "source", tmp_path / "run"
    (repo / "src/number_compiler").mkdir(parents=True)
    (repo / "src/number_compiler/__init__.py").write_text("VALUE = 1\n")
    run.mkdir()
    roots = {
        name: tmp_path / name for name in ("runner", "native", "pure", "toolchain")
    }
    for path in roots.values():
        (path / "bin").mkdir(parents=True)
        (path / "bin/python").write_text("test interpreter")
    for name in ("native", "pure"):
        (roots[name] / "pyvenv.cfg").write_text("home = fixture\n")
    (roots["native"] / "lib64").symlink_to("lib", target_is_directory=True)
    wheels: list[Path] = []
    suffix = cast(str, sysconfig.get_config_var("EXT_SUFFIX"))
    for mode in ("native", "pure"):
        wheel = tmp_path / (mode + ".whl")
        members = {"number_compiler/__init__.py": b"VALUE = 1\n"}
        if mode == "native":
            members.update(
                {
                    f"number_compiler/kernels/{name}{suffix}": name.encode()
                    for name in EXTENSION_FLAGS
                }
            )
        site = roots[mode] / "lib/python3.15/site-packages"
        write_installed_fixture(wheel, site, members)
        wheels.append(wheel)

    def source(_root: Path) -> GitSource:
        return SOURCE

    def versions(_root: Path) -> dict[str, str]:
        return {"python": "fixture"}

    monkeypatch.setattr(origin, "git_source", source)
    monkeypatch.setattr(execution, "git_source", source)
    monkeypatch.setattr("devtools.checks.test_run_evidence.git_source", source)
    monkeypatch.setattr(origin, "observe_tool_versions", versions)
    monkeypatch.setattr(
        origin,
        "_runner_roots",
        lambda: (roots["runner"].resolve(), roots["toolchain"].resolve()),
    )
    monkeypatch.setenv("NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON", "/foreign/python")
    supplied = {
        "NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON": str(roots["native"] / "bin/python"),
        "NUMBER_COMPILER_INSTALLED_PYTHON": str(roots["native"] / "bin/python"),
        "NUMBER_COMPILER_INSTALLED_PURE_PYTHON": str(roots["pure"] / "bin/python"),
    }
    environment = execution.turn_environment(repo, supplied)
    ctx = origin.capture_origin_context(
        repo,
        run,
        wheels=(wheels[0], wheels[1]),
        runtime_roots=roots,
        tool_versions={"python": "fixture"},
        base_environment=environment,
    )
    return ctx, supplied


def _junit(attempt: Path) -> None:
    root = ET.Element("testsuites")
    suite = ET.SubElement(
        root, "testsuite", tests="1", failures="0", errors="0", skipped="0"
    )
    properties = ET.SubElement(suite, "properties")
    for name, value in (
        (GIT_COMMIT_BEFORE, SOURCE.commit),
        (GIT_COMMIT_AFTER, SOURCE.commit),
        (GIT_TREE_BEFORE, SOURCE.tree),
        (GIT_TREE_AFTER, SOURCE.tree),
        (GIT_OBJECT_FORMAT_BEFORE, SOURCE.object_format),
        (GIT_OBJECT_FORMAT_AFTER, SOURCE.object_format),
        (GIT_DIRTY_BEFORE, "false"),
        (GIT_DIRTY_AFTER, "false"),
        (PROVENANCE_MODE, "acceptance"),
        (HOST_CAPABILITIES, host_platform().manifest()),
        (MANIFEST, json.dumps([NODE])),
        (EXECUTION_MODE, "parallel-worker"),
    ):
        ET.SubElement(properties, "property", name=name, value=value)
    case = ET.SubElement(suite, "testcase", time="0.1")
    props = ET.SubElement(case, "properties")
    ET.SubElement(props, "property", name=NODE_ID, value=NODE)
    ET.ElementTree(root).write(attempt / "all.xml")
    rows = [{"phase": "collection", "selected_items": 1}]
    rows += [
        {"nodeid": NODE, "phase": phase, "outcome": "passed"}
        for phase in ("setup", "call", "teardown")
    ]
    rows.append({"status": "finished", "exitstatus": 0, "truncated": False})
    (attempt / "all.phases.jsonl").write_text(
        "".join(json.dumps(row) + "\n" for row in rows)
    )


def _guard(
    monkeypatch: pytest.MonkeyPatch,
    *,
    outcome: str = "completed",
    tamper: bool = False,
    cleanup: bool = True,
) -> None:
    def fake(
        command: tuple[str, ...], *, output: Path, **_kwargs: object
    ) -> GuardResult:
        attempt = output.parent
        output.write_text("guarded output")
        if "--collect-only" in command:
            (attempt / "nodes.json").write_text(json.dumps([[NODE, False]]))
        else:
            _junit(attempt)
            if tamper:
                (attempt / "selection.json").write_text(json.dumps([[NODE, False]]))
        return GuardResult(
            1,
            outcome,
            0 if outcome == "completed" else 1,
            1,
            100,
            PYTHON_MEMORY_BYTES,
            "fixture",
            0.1,
            1,
            0,
            "",
            cleanup,
        )

    monkeypatch.setattr(execution, "run_guarded", fake)


def _collected(ctx: origin.OriginContext, env: dict[str, str]) -> Path:
    attempt = ctx.run_root / "collection"
    origin.run_collection_with_origin(ctx, attempt, environment=env)
    collection = attempt / "nodes.json"
    origin.verify_collection_origin(ctx, collection)
    return collection


def test_durable_turns_promote_only_guarded_scratch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import durable_receipts
    from devtools.checks.artifact_promotion import PromotionEvidence, promote_artifacts

    ctx, env = _fixture(tmp_path, monkeypatch)
    _guard(monkeypatch)
    run = tmp_path.resolve() / "durable-run"
    run.mkdir(mode=0o700)
    bounded = run / "bounded"
    bounded.mkdir(mode=0o700)

    class Anchor:
        fd = os.open(run, os.O_RDONLY | os.O_DIRECTORY)

        def check(self) -> None:
            assert os.fstat(self.fd).st_ino == run.stat().st_ino

    anchor = Anchor()

    class Owner:
        path = run
        durable = True
        closed = False

        def ensure_durable_directory(self, relative: str) -> None:
            from devtools.checks.artifact_promotion import ensure_run_directory

            ensure_run_directory(cast(AnchoredRun, anchor), relative)

        def promote_tree(
            self, scratch: Path, inventory: Mapping[str, str], guard: Mapping[str, Any]
        ) -> dict[str, object]:
            facts = PromotionEvidence(
                tuple(guard["command"]),
                guard["source_before"],
                guard["source_after"],
                guard["outcome"],
                guard["child_returncode"],
                guard["cleanup_confirmed"],
            )
            return promote_artifacts(
                scratch, cast(AnchoredRun, anchor), inventory, facts
            )

    def write(path: Path, data: bytes, _repo: Path) -> None:
        path.write_bytes(data)
        path.chmod(0o600)

    def accept_root(*_args: object) -> None:
        return None

    monkeypatch.setattr(durable_receipts, "require_durable_receipt_root", accept_root)
    monkeypatch.setattr(durable_receipts, "write_durable_receipt", write)
    ctx = replace(
        ctx, run_root=bounded, durable=True, durable_run=cast(EvidenceRun, Owner())
    )
    try:
        collection = _collected(ctx, env)
        plan, shard = _plan(ctx, collection)
        attempt = bounded / "attempt"
        origin.run_shard_with_origin(
            ctx, attempt, shard, environment=env, collection=collection, plan=plan
        )
        origin.verify_shard_origin(ctx, attempt, shard)
        origin_path = origin.origin_path(ctx, attempt)
        saved = origin_path.read_text()
        altered = json.loads(saved)
        altered["promotion"]["command"].append("--wrong")
        origin_path.write_text(json.dumps(altered))
        with pytest.raises(ValueError, match="executed guard"):
            origin.verify_shard_origin(ctx, attempt, shard)
        origin_path.write_text(saved)
        _guard(monkeypatch, cleanup=False)
        with pytest.raises(PreserveAcceptanceCheckoutError):
            origin.run_shard_with_origin(
                ctx,
                bounded / "unretired",
                shard,
                environment=env,
                collection=collection,
                plan=plan,
            )
        assert not (bounded / "unretired").exists()
        (attempt / "all.xml").write_text("tampered")
        with pytest.raises(ValueError):
            origin.verify_shard_origin(ctx, attempt, shard)
    finally:
        os.close(anchor.fd)


def _plan(ctx: origin.OriginContext, collection: Path) -> tuple[Path, Shard]:
    weights = {NODE: 1}
    shards = bounded_shards(((NODE, False),), weights)
    plan = ctx.run_root / "plan.json"
    plan.write_text(
        json.dumps(
            {
                "weights": weights,
                "shards": [
                    {
                        "name": s.name,
                        "mode": s.mode,
                        "nodes": [list(n) for n in s.nodes],
                    }
                    for s in shards
                ],
            }
        )
    )
    origin.issue_plan_origin(ctx, collection, plan)
    return plan, shards[0]


def _verified_attempt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[origin.OriginContext, dict[str, str], Path, Shard]:
    ctx, env = _fixture(tmp_path, monkeypatch)
    _guard(monkeypatch)
    collection = _collected(ctx, env)
    plan, shard = _plan(ctx, collection)
    attempt = ctx.run_root / "attempt"
    origin.run_shard_with_origin(
        ctx, attempt, shard, environment=env, collection=collection, plan=plan
    )
    return ctx, env, attempt, shard


def test_guarded_origins_bind_collection_plan_shard_and_reject_tamper(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, _env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    origin.verify_shard_origin(ctx, attempt, shard)
    (attempt / "all.xml").write_text("replacement")
    with pytest.raises(ValueError, match="artifact changed"):
        origin.verify_shard_origin(ctx, attempt, shard)


def test_verified_shard_rejects_different_source_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, _env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    changed = GitSource(SOURCE.commit, "c" * 40, SOURCE.object_format, False)

    def changed_source(_root: Path) -> GitSource:
        return changed

    monkeypatch.setattr(origin, "git_source", changed_source)
    with pytest.raises(ValueError, match="source changed"):
        origin.verify_shard_origin(ctx, attempt, shard)


@pytest.mark.parametrize(
    "case",
    (
        "guard",
        "cleanup",
        "success_without_cleanup",
        "selection",
        "wheel",
        "environment",
    ),
)
def test_untrusted_turn_never_issues_shard_origin(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, case: str
) -> None:
    ctx, env = _fixture(tmp_path, monkeypatch)
    _guard(monkeypatch)
    collection = _collected(ctx, env)
    plan, shard = _plan(ctx, collection)
    if case == "guard":
        _guard(monkeypatch, outcome="timeout")
    elif case == "cleanup":
        _guard(monkeypatch, outcome="timeout", cleanup=False)
    elif case == "success_without_cleanup":
        _guard(monkeypatch, cleanup=False)
    elif case == "selection":
        _guard(monkeypatch, tamper=True)
    elif case == "wheel":
        Path(str(ctx.wheels[0]["path"])).write_bytes(b"changed")
    else:
        env = {**env, "ADDED_SETTING": "changed"}
    attempt = ctx.run_root / "attempt"
    with pytest.raises((ValueError, PreserveAcceptanceCheckoutError)):
        origin.run_shard_with_origin(
            ctx, attempt, shard, environment=env, collection=collection, plan=plan
        )
    assert not (ctx.run_root / "shard-origins/attempt.json").exists()


def test_failed_collection_cannot_issue_origin(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, env = _fixture(tmp_path, monkeypatch)
    _guard(monkeypatch, outcome="timeout")
    with pytest.raises(ValueError, match="unsuccessful"):
        origin.run_collection_with_origin(
            ctx, ctx.run_root / "collection", environment=env
        )
    assert not (ctx.run_root / "shard-origins/collection.json").exists()


def test_installed_wheel_rejects_extra_and_forged_bytecode(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import py_compile

    ctx, _ = _fixture(tmp_path, monkeypatch)
    wheel = Path(str(ctx.wheels[1]["path"]))
    environment = tmp_path / "pure"
    package = environment / "lib/python3.15/site-packages/number_compiler"
    check = cast(
        Callable[[Path, Path], None], private_test_attribute(origin, "_wheel_installed")
    )
    source = package / "__init__.py"
    cache = Path(cast(str, py_compile.compile(str(source), doraise=True)))
    check(wheel, environment)
    valid = cache.read_bytes()
    other = tmp_path / "other.py"
    other.write_text("VALUE = 2\n")
    forged = Path(
        cast(str, py_compile.compile(str(other), dfile=str(source), doraise=True))
    ).read_bytes()
    cache.write_bytes(valid[:16] + forged[16:])
    with pytest.raises(ValueError, match="bytecode"):
        check(wheel, environment)
    cache.write_bytes(valid + b"extra")
    with pytest.raises(ValueError, match="bytecode"):
        check(wheel, environment)
    cache.write_bytes(valid)
    extra = package / "injected.py"
    extra.write_text("VALUE = 3\n")
    with pytest.raises(ValueError, match="bytecode"):
        check(wheel, environment)
    extra.unlink()
    check(wheel, environment)


def test_installed_resume_rechecks_new_venv_and_binds_wheel_kind(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import shutil
    from dataclasses import replace

    ctx, env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    roots = {name: path for name, path, _ in ctx.runtime_roots}
    moved = dict(env)
    for kind, key in (
        ("native", "NUMBER_COMPILER_INSTALLED_PYTHON"),
        ("pure", "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"),
    ):
        roots[kind] = shutil.copytree(
            roots[kind], tmp_path / ("fresh-" + kind), symlinks=True
        )
        moved[key] = str(roots[kind] / "bin/python")
    native, pure = (Path(str(w["path"])) for w in ctx.wheels)

    def capture(
        settings: dict[str, str], pair: tuple[Path, Path]
    ) -> origin.OriginContext:
        return origin.capture_origin_context(
            ctx.repository,
            ctx.run_root,
            wheels=pair,
            runtime_roots=roots,
            tool_versions=dict(ctx.tool_versions),
            base_environment=execution.turn_environment(ctx.repository, settings),
        )

    with pytest.raises(ValueError, match="installed wheel pair"):
        capture(moved, (native, pure))
    moved["NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON"] = moved[
        "NUMBER_COMPILER_INSTALLED_PYTHON"
    ]
    refreshed = capture(moved, (native, pure))
    origin.verify_shard_origin(refreshed, attempt, shard)
    with pytest.raises(ValueError, match="context"):
        origin.verify_shard_origin(
            replace(refreshed, wheels=refreshed.wheels[::-1]), attempt, shard
        )
    with pytest.raises(ValueError):
        capture(moved, (pure, native))
    with pytest.raises(ValueError, match="installed wheel pair"):
        capture({}, (native, pure))
    with pytest.raises(ValueError, match="installed wheel pair"):
        capture(env, (native, pure))
    other = tmp_path / "other.whl"
    shutil.copyfile(native, other)
    with other.open("ab") as stream:
        stream.write(b"changed archive digest")
    changed = capture(moved, (other, pure))
    with pytest.raises(ValueError, match="context"):
        origin.verify_shard_origin(changed, attempt, shard)


def test_portable_environment_binds_flags_and_normalizes_owner_paths(
    tmp_path: Path,
) -> None:
    from devtools.checks.shard_reuse_inputs import portable_environment

    first = tmp_path / "first"
    second = tmp_path / "second"
    first.mkdir()
    second.mkdir()

    def env(root: Path) -> dict[str, str]:
        root = root.resolve()
        return {
            "NUMBER_COMPILER_ACCEPTANCE_ROOT": str(root),
            "PYTHONPATH": str(root / "src"),
            "NUMBER_COMPILER_INSTALLED_PYTHON": str(root / "native/bin/python"),
            "EXTRA_FLAG": "enabled",
        }

    before = portable_environment(env(first), first)
    assert portable_environment(env(second), second) == before
    changed = env(second)
    changed["EXTRA_FLAG"] = "disabled"
    assert portable_environment(changed, second) != before
    changed = env(second)
    changed["PYTHONPATH"] = "/foreign"
    with pytest.raises(ValueError, match="foreign"):
        portable_environment(changed, second)


def test_shard_runtime_checks_bracket_nested_validation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, _env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    actual_tree = cast(Callable[[Path], str], private_test_attribute(origin, "_tree"))
    seen: list[Path] = []

    def counting_tree(path: Path) -> str:
        seen.append(path)
        return actual_tree(path)

    monkeypatch.setattr(origin, "_tree", counting_tree)
    origin.verify_shard_origin(ctx, attempt, shard)
    assert len(seen) == 2 * len(ctx.runtime_roots)

    original_plan = cast(
        Callable[..., tuple[Shard, ...]],
        private_test_attribute(origin, "_verify_plan_origin"),
    )

    def tampering_plan(
        context: origin.OriginContext,
        collection: Path,
        plan: Path,
    ) -> tuple[Shard, ...]:
        result = original_plan(context, collection, plan)
        root = ctx.runtime_roots[0][1]
        (root / "bin/python").write_text("changed interpreter")
        return result

    monkeypatch.setattr(origin, "_verify_plan_origin", tampering_plan)
    with pytest.raises(ValueError, match="environment or toolchain changed"):
        origin.verify_shard_origin(ctx, attempt, shard)


def test_shard_rejects_wheel_changed_during_nested_validation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, _env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    original = cast(
        Callable[..., tuple[Shard, ...]],
        private_test_attribute(origin, "_verify_plan_origin"),
    )

    def tampering_plan(
        context: origin.OriginContext,
        collection: Path,
        plan: Path,
    ) -> tuple[Shard, ...]:
        result = original(context, collection, plan)
        wheel = Path(str(ctx.wheels[0]["path"]))
        wheel.write_bytes(wheel.read_bytes() + b"changed")
        return result

    monkeypatch.setattr(origin, "_verify_plan_origin", tampering_plan)
    with pytest.raises(ValueError, match="wheel changed"):
        origin.verify_shard_origin(ctx, attempt, shard)


def test_merge_batch_expires_and_detects_runtime_change(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ctx, _env, attempt, shard = _verified_attempt(tmp_path, monkeypatch)
    with origin.verified_origin_batch(ctx) as expired:
        pass
    with pytest.raises(ValueError, match="expired origin batch"):
        expired.shard(attempt, shard)
    with pytest.raises(ValueError, match="environment or toolchain changed"):
        with origin.verified_origin_batch(ctx) as checks:
            checks.shard(attempt, shard)
            (ctx.runtime_roots[0][1] / "timer.pyc").write_bytes(b"unexpected")

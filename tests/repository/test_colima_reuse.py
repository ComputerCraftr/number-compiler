"""Colima reuse requires a live-issued origin and untampered artifacts."""

from __future__ import annotations

import hashlib
import json
import tempfile
from collections.abc import Generator
from pathlib import Path
from typing import TypedDict
from unittest.mock import Mock

import pytest

from devtools.checks import colima_reuse, durable_receipts
from devtools.checks.colima_retirement import ColimaFence
from devtools.checks.durable_receipts import AnchoredRun
from devtools.checks.guard_output import GuardResult
from devtools.git_source import GitSource


class _SmokeOptions(TypedDict):
    context: str
    image: str
    arch: str
    minor: str
    lock: Path
    wheelhouse: Path
    wheel_sha: str


@pytest.fixture
def store(monkeypatch: pytest.MonkeyPatch) -> Generator[Path, None, None]:
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="colima-reuse-", dir=parent) as directory:
        root = Path(directory)
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", str(root / "store"))
        monkeypatch.setattr(
            durable_receipts,
            "_git",
            Mock(return_value=f"worktree {root / 'repo'}\0".encode()),
        )
        yield root


def test_colima_reuse_rejects_origin_artifact_wheel_and_runtime_changes(
    store: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import shard_reuse_inputs

    repo = store / "repo"
    repo.mkdir()
    source = GitSource("a" * 40, "b" * 40, "sha1", False)
    monkeypatch.setattr(colima_reuse, "git_source", Mock(return_value=source))
    match_tree = Mock(return_value=True)
    monkeypatch.setattr(shard_reuse_inputs, "matches_document_tree", match_tree)
    monkeypatch.setattr(
        colima_reuse,
        "validate_outputs",
        Mock(return_value=("native/native.whl", "pure/pure.whl")),
    )
    inputs: dict[str, object] = {
        "tree": source.tree,
        "object_format": source.object_format,
        "context": "colima",
        "image": "image",
        "image_id": "sha256:" + "c" * 64,
        "guest_arch": "aarch64",
        "guest_minor": "3.12",
        "daemon_id": "daemon",
        "daemon_endpoint_sha256": "d" * 64,
        "lease_path_sha256": "e" * 64,
        "lease_identity": [1, 2],
        "wheelhouse": {"build.whl": "f" * 64},
        "checkers": {"fixture": "1" * 64},
        "tools": {"docker": {"sha256": "2" * 64}},
        "host_python": "fixture",
        "policy": {"version": 1},
        "environment_sha256": "3" * 64,
    }
    monkeypatch.setattr(colima_reuse, "observe_inputs", Mock(return_value=inputs))
    root = durable_receipts.ensure_private_run_store(repo)
    owner = AnchoredRun(root / "linux-smoke-fixture", repo)
    run = owner.root
    for name, data in (
        ("artifacts/native/native.whl", b"native"),
        ("artifacts/pure/pure.whl", b"pure"),
        ("linux.log", b"ok"),
    ):
        path = run / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    artifacts = [
        {"path": name, "sha256": hashlib.sha256((run / name).read_bytes()).hexdigest()}
        for name in (
            "artifacts/native/native.whl",
            "artifacts/pure/pure.whl",
            "linux.log",
        )
    ]
    fence_dir = store / "fence"
    fence_dir.mkdir()
    info = fence_dir.stat()
    fence = ColimaFence(
        "colima", "endpoint", "daemon", "a" * 32, fence_dir, (info.st_dev, info.st_ino)
    )
    fence.cidfile.write_text("d" * 64)
    monkeypatch.setattr(ColimaFence, "retired", Mock(return_value=True))
    argv = ("docker", "fixture")
    guard = GuardResult(1, "completed", 0, 1.0, None, 1, "fixture", 1, 1, 0, "", True)
    receipt: dict[str, object] = {
        "schema": 1,
        "scope": "installed-linux-smoke-only",
        "source": source.as_dict(),
        "guest_retired": True,
        "exit_code": 0,
        "context": "colima",
        "image": "image",
        "image_id": inputs["image_id"],
        "guest_architecture": "aarch64",
        "guest_python_minor": "3.12",
        "docker_daemon_id": "daemon",
        "container_id": "d" * 64,
        "container_name": fence.name,
        "fence_nonce": fence.nonce,
        "command_sha256": hashlib.sha256(
            json.dumps(argv, separators=(",", ":")).encode()
        ).hexdigest(),
        "docker_endpoint_sha256": inputs["daemon_endpoint_sha256"],
        "lease_path_sha256": inputs["lease_path_sha256"],
        "lease_identity": inputs["lease_identity"],
        "wheelhouse": inputs["wheelhouse"],
        "checker_inventory": inputs["checkers"],
        "tools": inputs["tools"],
        "host_python": "fixture",
        "policy": inputs["policy"],
        "promotion": {"source": source.as_dict(), "artifacts": artifacts},
    }
    owner.write("receipt.json", json.dumps(receipt).encode(), replace=False)
    args: _SmokeOptions = {
        "context": "colima",
        "image": "image",
        "arch": "aarch64",
        "minor": "3.12",
        "lock": store / "lock",
        "wheelhouse": store / "wheelhouse",
        "wheel_sha": "f" * 64,
    }
    wheels = {
        "native": run / "artifacts/native/native.whl",
        "pure": run / "artifacts/pure/pure.whl",
    }
    with pytest.raises((FileNotFoundError, ValueError)):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    bad_guard = GuardResult(
        1, "timeout", -1, 1.0, None, 1, "fixture", 1, 1, 0, "", True
    )
    with pytest.raises(ValueError):
        colima_reuse.issue_colima_origin(
            owner,
            **args,
            started_environment_sha256="3" * 64,
            fence=fence,
            argv=argv,
            guard=bad_guard,
        )
    with pytest.raises(ValueError):
        colima_reuse.issue_colima_origin(
            owner,
            **args,
            started_environment_sha256="3" * 64,
            fence=fence,
            argv=("wrong",),
            guard=guard,
        )
    monkeypatch.setattr(ColimaFence, "retired", Mock(return_value=False))
    with pytest.raises(ValueError):
        colima_reuse.issue_colima_origin(
            owner,
            **args,
            started_environment_sha256="3" * 64,
            fence=fence,
            argv=argv,
            guard=guard,
        )
    monkeypatch.setattr(ColimaFence, "retired", Mock(return_value=True))
    colima_reuse.issue_colima_origin(
        owner,
        **args,
        started_environment_sha256="3" * 64,
        fence=fence,
        argv=argv,
        guard=guard,
    )
    assert (
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)[
            "reused_from_commit"
        ]
        == source.commit
    )
    match_tree.assert_called_with(repo, source.commit, source.tree)
    # A verified prose-only descendant may have a different full tree, but
    # no other observed input may change or disappear.
    inputs["tree"] = "e" * 40
    assert (
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)[
            "reused_from_commit"
        ]
        == source.commit
    )
    match_tree.return_value = False
    with pytest.raises(ValueError, match="historical Colima source"):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    match_tree.return_value = True
    inputs["unknown_runtime_input"] = "changed"
    with pytest.raises(ValueError, match="runtime inputs"):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    del inputs["unknown_runtime_input"]
    inputs["environment_sha256"] = "9" * 64
    with pytest.raises(ValueError, match="runtime inputs"):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    inputs["environment_sha256"] = "3" * 64
    inputs["tree"] = source.tree
    inputs["image_id"] = "sha256:" + "4" * 64
    with pytest.raises(ValueError):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    inputs["image_id"] = "sha256:" + "c" * 64
    with pytest.raises(ValueError):
        colima_reuse.verify_colima_reuse(
            run, repo, {"native": wheels["pure"], "pure": wheels["native"]}, **args
        )
    old = wheels["native"].read_bytes()
    wheels["native"].write_bytes(b"altered")
    with pytest.raises(ValueError):
        colima_reuse.verify_colima_reuse(run, repo, wheels, **args)
    wheels["native"].write_bytes(old)
    owner.close()


def test_guard_callback_requires_success_and_retirement(
    store: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import proof_turn

    lock = store / "lease"
    output = store / "output"
    seen: list[GuardResult] = []
    guard = GuardResult(1, "completed", 0, 1.0, None, 1, "fixture", 1, 1, 0, "", True)
    monkeypatch.setattr(proof_turn, "run_guarded", Mock(return_value=guard))
    assert (
        proof_turn.run_short_turn(
            ("fixture",),
            store,
            lock,
            output,
            external=True,
            extra_retired=lambda: True,
            completed_guard=seen.append,
        )
        == 0
    )
    assert seen == [guard]
    seen.clear()
    monkeypatch.setattr(
        proof_turn,
        "run_guarded",
        Mock(
            return_value=GuardResult(
                1, "child_failed", 1, 1.0, None, 1, "fixture", 1, 1, 0, "", True
            )
        ),
    )
    assert (
        proof_turn.run_short_turn(
            ("fixture",),
            store,
            lock,
            output,
            external=True,
            extra_retired=lambda: True,
            completed_guard=seen.append,
        )
        == 1
    )
    assert not seen
    monkeypatch.setattr(proof_turn, "run_guarded", Mock(return_value=guard))
    with pytest.raises(proof_turn.TurnQuarantined):
        proof_turn.run_short_turn(
            ("fixture",),
            store,
            lock,
            output,
            external=True,
            extra_retired=lambda: False,
            completed_guard=seen.append,
        )
    assert not seen


def test_cli_uses_detached_environment_and_restores_caller(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import os

    from devtools.checks import linux_release_smoke

    monkeypatch.setenv("CODEX_TOOL_CALL_ID", "transient")
    monkeypatch.setenv("SHLVL", "17")
    monkeypatch.setenv("PYTHONDONTWRITEBYTECODE", "0")
    monkeypatch.setenv("COLIMA_TEST_CUSTOM_INPUT", "bound")
    seen: dict[str, str] = {}

    def capture(_argv: list[str]) -> int:
        seen.update(os.environ)
        return 0

    monkeypatch.setattr(linux_release_smoke, "_main", capture)
    assert linux_release_smoke.main([]) == 0
    assert "CODEX_TOOL_CALL_ID" not in seen
    assert "SHLVL" not in seen
    assert seen["PYTHONDONTWRITEBYTECODE"] == "1"
    assert seen["COLIMA_TEST_CUSTOM_INPUT"] == "bound"
    assert os.environ["CODEX_TOOL_CALL_ID"] == "transient"
    assert os.environ["PYTHONDONTWRITEBYTECODE"] == "0"


def test_cli_passes_original_artifact_paths_to_reuse_verifier(
    store: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import linux_release_smoke

    repo = store / "repo"
    repo.mkdir()
    prior = store / "original"
    native = prior / "artifacts/native/original.whl"
    pure = prior / "artifacts/pure/original.whl"
    native.parent.mkdir(parents=True)
    pure.parent.mkdir(parents=True)
    native.write_bytes(b"native")
    pure.write_bytes(b"pure")
    monkeypatch.setattr(linux_release_smoke, "check_source", Mock(return_value={}))
    verifier = Mock(
        return_value={"reused_from_commit": "a" * 40, "input_digest": "b" * 64}
    )
    monkeypatch.setattr(colima_reuse, "verify_colima_reuse", verifier)
    assert (
        linux_release_smoke.main(
            [
                "--repo",
                str(repo),
                "--revision",
                "c" * 40,
                "--wheelhouse",
                str(store / "wheelhouse"),
                "--build-wheel-sha256",
                "d" * 64,
                "--image",
                "image",
                "--lock",
                str(store / "lock"),
                "--scratch-parent",
                str(store),
                "--architecture",
                "aarch64",
                "--python-minor",
                "3.12",
                "--verify-reuse",
                str(prior),
                "--native-wheel",
                str(native),
                "--pure-wheel",
                str(pure),
            ]
        )
        == 0
    )
    assert verifier.call_args.args[:3] == (
        prior,
        repo.resolve(),
        {"native": native, "pure": pure},
    )

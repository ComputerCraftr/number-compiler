"""Forward-only candidate matching for owner-issued Colima smoke evidence."""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import stat
import sys
import tempfile
from collections.abc import Mapping
from pathlib import Path

from devtools.checks.artifact_promotion import verify_promoted_artifact
from devtools.checks.colima_retirement import ColimaFence
from devtools.checks.durable_receipts import (
    AnchoredRun,
    durable_receipt_root,
    ensure_private_run_store,
    read_validated_scratch,
    require_durable_receipt_root,
    require_private_store,
    write_durable_receipt,
)
from devtools.checks.guard_output import GuardResult
from devtools.checks.linux_release_smoke import (
    checker_inventory,
    copy_wheelhouse,
    image_identity,
    lock_identity,
    tool_identity,
    validate_outputs,
)
from devtools.checks.test_run_evidence import file_sha256
from devtools.checks.validation_policy import evidence_limits
from devtools.git_source import git_source
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def _json_digest(value: object) -> str:
    return hashlib.sha256(
        json.dumps(
            value, sort_keys=True, separators=(",", ":"), allow_nan=False
        ).encode()
    ).hexdigest()


def _safe_run(repo: Path, run: Path) -> Path:
    if not run.is_absolute() or run.is_symlink():
        raise ValueError("unsafe Colima run")
    checked = require_durable_receipt_root(run, repo)
    if checked != run or run.parent != ensure_private_run_store(repo):
        raise ValueError("foreign Colima run")
    info = run.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError("unsafe Colima run ownership")
    return run


def _origin_store(repo: Path, *, create: bool) -> Path:
    root = require_private_store(durable_receipt_root(repo), repo)
    store = root / "colima-origins"
    if create and not store.exists():
        store.mkdir(mode=0o700)
    return require_private_store(store, repo)


def _wheel_paths(run: Path) -> dict[str, Path]:
    wheels: dict[str, Path] = {}
    for kind in ("native", "pure"):
        found = list((run / "artifacts" / kind).glob("*.whl"))
        if len(found) != 1 or found[0].is_symlink() or not found[0].is_file():
            raise ValueError("missing or ambiguous Colima wheel")
        wheels[kind] = found[0]
    return wheels


def _validate_receipt(repo: Path, run: Path) -> dict[str, object]:
    run = _safe_run(repo, run)
    path = run / "receipt.json"
    if path.is_symlink() or not path.is_file():
        raise ValueError("missing Colima receipt")
    payload, _digest = read_validated_scratch(path, 2 * 1024**2)
    receipt = string_keyed_mapping(json.loads(payload))
    if (
        receipt is None
        or receipt.get("schema") != 1
        or receipt.get("scope") != "installed-linux-smoke-only"
        or receipt.get("guest_retired") is not True
        or type(receipt.get("exit_code")) is not int
        or receipt.get("exit_code") != 0
    ):
        raise ValueError("Colima receipt is not a successful retired guest")
    source = string_keyed_mapping(receipt.get("source"))
    promotion = string_keyed_mapping(receipt.get("promotion"))
    checkers = string_keyed_mapping(receipt.get("checker_inventory"))
    if (
        source is None
        or source.get("git_dirty") is not False
        or promotion is None
        or promotion.get("source") != source
        or checkers is None
    ):
        raise ValueError("incomplete Colima provenance")
    artifacts = promotion.get("artifacts")
    if not is_object_list(artifacts) or not artifacts:
        raise ValueError("missing Colima artifact inventory")
    names: set[str] = set()
    for raw in artifacts:
        row = string_keyed_mapping(raw)
        if (
            row is None
            or not isinstance(row.get("path"), str)
            or not isinstance(row.get("sha256"), str)
        ):
            raise ValueError("invalid Colima artifact")
        name, digest = str(row["path"]), str(row["sha256"])
        if name in names or re.fullmatch(r"[0-9a-f]{64}", digest) is None:
            raise ValueError("duplicate or invalid Colima artifact")
        names.add(name)
        verify_promoted_artifact(run, name, digest)
    if "linux.log" not in names:
        raise ValueError("missing guarded guest log")
    arch, minor = receipt.get("guest_architecture"), receipt.get("guest_python_minor")
    if not isinstance(arch, str) or not isinstance(minor, str):
        raise ValueError("missing Colima ABI")
    checked = {key: value for key, value in checkers.items() if isinstance(value, str)}
    if len(checked) != len(checkers):
        raise ValueError("invalid checker inventory")
    outputs = validate_outputs(run / "artifacts", repo, checked, arch, minor)
    if {"artifacts/" + name for name in outputs} | {"linux.log"} != names:
        raise ValueError("Colima artifact inventory differs")
    _wheel_paths(run)
    return dict(receipt)


def observe_inputs(
    repo: Path,
    *,
    context: str,
    image: str,
    arch: str,
    minor: str,
    lock: Path,
    wheelhouse: Path,
    wheel_sha: str,
) -> dict[str, object]:
    """Observe complete tracked input tree and effective local tool identities."""
    repo = repo.resolve(strict=True)
    before = git_source(repo)
    if (
        before.dirty
        or not context
        or re.fullmatch(r"[a-z0-9_]+", arch) is None
        or re.fullmatch(r"3\.[0-9]+", minor) is None
    ):
        raise ValueError("missing current source or daemon context")
    from devtools.checks.colima_retirement import ColimaFence

    with tempfile.TemporaryDirectory(prefix="colima-reuse-inputs-") as directory:
        scratch = Path(directory).resolve(strict=True)
        locked_wheel = copy_wheelhouse(repo, wheelhouse, wheel_sha, scratch / "wheels")
        fence = ColimaFence.prepare(context, scratch)
        daemon_endpoint, daemon_id = fence.endpoint, fence.daemon_id
    observed = image_identity(context, image)
    checkers = checker_inventory(repo)
    tools = {
        name: tool_identity(executable)
        for name, executable in (
            ("git", "git"),
            ("docker", "docker"),
            ("python", sys.executable),
        )
    }
    if git_source(repo) != before:
        raise ValueError("source changed during Colima input capture")
    return {
        "schema": 1,
        "tree": before.tree,
        "object_format": before.object_format,
        "platform": platform.platform(),
        "host_arch": platform.machine(),
        "host_python": sys.version,
        "context": context,
        "image": image,
        "image_id": observed,
        "guest_arch": arch,
        "guest_minor": minor,
        "daemon_endpoint_sha256": hashlib.sha256(
            os.fsencode(daemon_endpoint)
        ).hexdigest(),
        "daemon_id": daemon_id,
        "lease_path_sha256": hashlib.sha256(os.fsencode(lock)).hexdigest(),
        "lease_identity": list(lock_identity(lock)),
        "wheelhouse": locked_wheel,
        "checkers": checkers,
        "tools": {
            name: {
                "path_sha256": hashlib.sha256(os.fsencode(row["path"])).hexdigest(),
                "sha256": row["sha256"],
                "version": row["version"],
            }
            for name, row in tools.items()
        },
        "environment_sha256": _json_digest(dict(os.environ)),
        "policy": evidence_limits(),
    }


def _receipt_matches_inputs(
    receipt: Mapping[str, object], inputs: Mapping[str, object]
) -> None:
    """Require the guest's recorded observations to equal fresh observations."""
    source = string_keyed_mapping(receipt.get("source"))
    pairs = {
        "context": "context",
        "image": "image",
        "image_id": "image_id",
        "guest_architecture": "guest_arch",
        "guest_python_minor": "guest_minor",
        "docker_daemon_id": "daemon_id",
        "docker_endpoint_sha256": "daemon_endpoint_sha256",
        "lease_path_sha256": "lease_path_sha256",
        "lease_identity": "lease_identity",
        "wheelhouse": "wheelhouse",
        "checker_inventory": "checkers",
        "tools": "tools",
        "host_python": "host_python",
        "policy": "policy",
    }
    if (
        source is None
        or source.get("git_tree") != inputs.get("tree")
        or source.get("git_object_format") != inputs.get("object_format")
        or any(receipt.get(old) != inputs.get(new) for old, new in pairs.items())
    ):
        raise ValueError("Colima execution and observed inputs differ")


def issue_colima_origin(
    owner: AnchoredRun,
    *,
    context: str,
    image: str,
    arch: str,
    minor: str,
    lock: Path,
    wheelhouse: Path,
    wheel_sha: str,
    started_environment_sha256: str,
    fence: ColimaFence,
    argv: tuple[str, ...],
    guard: GuardResult,
) -> Path:
    """Issue an origin only through the live owner after guest retirement."""
    repo = owner.repository.resolve(strict=True)
    owner.check()
    run = _safe_run(repo, owner.root)
    receipt = _validate_receipt(repo, run)
    expected_command = hashlib.sha256(
        json.dumps(argv, separators=(",", ":")).encode()
    ).hexdigest()
    cid_bytes, _ = read_validated_scratch(fence.cidfile, 1024)
    if (
        guard.outcome != "completed"
        or guard.child_returncode != 0
        or not guard.cleanup_confirmed
        or not fence.retired()
        or receipt.get("command_sha256") != expected_command
        or receipt.get("container_id") != cid_bytes.decode("ascii").strip()
        or receipt.get("container_name") != fence.name
        or receipt.get("fence_nonce") != fence.nonce
        or receipt.get("docker_daemon_id") != fence.daemon_id
    ):
        raise ValueError("Colima guarded execution or retirement not verified")
    inputs = observe_inputs(
        repo,
        context=context,
        image=image,
        arch=arch,
        minor=minor,
        lock=lock,
        wheelhouse=wheelhouse,
        wheel_sha=wheel_sha,
    )
    _receipt_matches_inputs(receipt, inputs)
    if inputs.get("environment_sha256") != started_environment_sha256:
        raise ValueError("Colima environment changed during execution")
    source = string_keyed_mapping(receipt["source"])
    live = git_source(repo)
    if source is None or source != live.as_dict():
        raise ValueError("Colima source changed before origin issuance")
    wheels = {name: file_sha256(path) for name, path in _wheel_paths(run).items()}
    payload = {
        "schema": 1,
        "kind": "colima-smoke-origin",
        "run": run.name,
        "receipt_sha256": file_sha256(run / "receipt.json"),
        "source": dict(source),
        "inputs": inputs,
        "input_digest": _json_digest(inputs),
        "wheels": wheels,
    }
    owner.check()
    path = _origin_store(repo, create=True) / f"{run.name}.json"
    write_durable_receipt(
        path,
        (json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n").encode(),
        repo,
    )
    owner.check()
    return path


def verify_colima_reuse(
    prior_run: Path,
    repo: Path,
    candidate_wheels: dict[str, Path],
    *,
    context: str,
    image: str,
    arch: str,
    minor: str,
    lock: Path,
    wheelhouse: Path,
    wheel_sha: str,
) -> dict[str, str]:
    """Revalidate origin, full artifacts and fresh inputs before a reuse hit."""
    from devtools.checks.shard_reuse_inputs import matches_document_tree

    repo = repo.resolve(strict=True)
    prior = _safe_run(repo, prior_run)
    path = _origin_store(repo, create=False) / f"{prior.name}.json"
    info = path.lstat()
    if (
        not stat.S_ISREG(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o600
        or info.st_nlink != 1
    ):
        raise ValueError("missing or unsafe Colima origin")
    payload, _digest = read_validated_scratch(path, 2 * 1024**2)
    origin = string_keyed_mapping(json.loads(payload))
    if (
        origin is None
        or origin.get("schema") != 1
        or origin.get("kind") != "colima-smoke-origin"
        or origin.get("run") != prior.name
        or origin.get("receipt_sha256") != file_sha256(prior / "receipt.json")
    ):
        raise ValueError("Colima origin differs from receipt")
    receipt = _validate_receipt(repo, prior)
    source = string_keyed_mapping(receipt.get("source"))
    inputs = observe_inputs(
        repo,
        context=context,
        image=image,
        arch=arch,
        minor=minor,
        lock=lock,
        wheelhouse=wheelhouse,
        wheel_sha=wheel_sha,
    )
    if (
        source is None
        or source != origin.get("source")
        or not isinstance(source.get("git_commit"), str)
        or not matches_document_tree(
            repo, str(source["git_commit"]), source.get("git_tree")
        )
    ):
        raise ValueError("historical Colima source differs")
    historical_inputs = string_keyed_mapping(origin.get("inputs"))
    if historical_inputs is None or origin.get("input_digest") != _json_digest(
        historical_inputs
    ):
        raise ValueError("Colima original inputs differ")
    _receipt_matches_inputs(receipt, historical_inputs)
    if set(historical_inputs) != set(inputs) or any(
        historical_inputs[key] != value
        for key, value in inputs.items()
        if key != "tree"
    ):
        raise ValueError("Colima runtime inputs differ")
    if set(candidate_wheels) != {"native", "pure"} or any(
        path.is_symlink() or not path.is_file() for path in candidate_wheels.values()
    ):
        raise ValueError("candidate wheel pair is incomplete")
    wheels = {
        kind: read_validated_scratch(path, 128 * 1024**2)[1]
        for kind, path in candidate_wheels.items()
    }
    if wheels != origin.get("wheels") or wheels != {
        kind: file_sha256(path) for kind, path in _wheel_paths(prior).items()
    }:
        raise ValueError("candidate wheels differ from installed evidence")
    return {
        "reused_from_commit": str(source["git_commit"]),
        "input_digest": str(origin["input_digest"]),
    }

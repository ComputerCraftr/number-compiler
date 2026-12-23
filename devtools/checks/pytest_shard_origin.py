"""Bind individually guarded collection and shard attempts to runner origins.

These records are not release-lane receipts. Native wheel build provenance and
external runtime hermeticity require separately authenticated package guards.
A full release still needs its ordinary exact-revision acceptance, quality,
wheel and proof join gates.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import marshal
import os
import platform
import stat
import sys
import sysconfig
import tempfile
import types
from collections.abc import Mapping
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Protocol
from uuid import UUID

from devtools.checks.guard_output import GuardResult
from devtools.checks.installed_distribution import (
    validate_wheel_contents,
    wheel_package_bytes,
)
from devtools.checks.pytest_commands import VALIDATION_MARK, pytest_command
from devtools.checks.pytest_partition import (
    COLLECTION_OPTION,
    SHARD_MODE_ENV,
    SHARD_OPTION,
)
from devtools.checks.pytest_plan import (
    PARTITION_PLUGIN,
    Shard,
    read_nodes,
    validate_phases,
)
from devtools.checks.pytest_policy import ACTIVE_TEST_ENV, FORBIDDEN_OVERRIDE_ENV
from devtools.checks.pytest_resume_plan import bounded_shards
from devtools.checks.test_run_evidence import (
    PROVENANCE_MODE_ENV,
    file_sha256,
    validate_worker_junit,
)
from devtools.checks.validation_policy import (
    POLICY_VERSION,
    PYTEST_RUNNER_ENV,
    PYTHON_MEMORY_BYTES,
    evidence_limits,
)
from devtools.git_source import git_source
from devtools.runs import tool_versions as observe_tool_versions

if TYPE_CHECKING:
    from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.kernels._native_build import EXTENSION_FLAGS


class CompletedTurn(Protocol):
    @property
    def guard(self) -> GuardResult: ...

    @property
    def record(self) -> Mapping[str, object]: ...

    @property
    def environment(self) -> Mapping[str, str]: ...


def _digest(value: object) -> str:
    return hashlib.sha256(
        json.dumps(
            value, sort_keys=True, separators=(",", ":"), ensure_ascii=True
        ).encode()
    ).hexdigest()


_INSTALLED = {
    "NUMBER_COMPILER_INSTALLED_PYTHON": "native",
    "NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON": "native",
    "NUMBER_COMPILER_INSTALLED_PURE_PYTHON": "pure",
}


def _base_environment(environment: Mapping[str, str]) -> str:
    ephemeral = {ACTIVE_TEST_ENV, SHARD_MODE_ENV, PYTEST_RUNNER_ENV}
    return _digest(
        {k: _INSTALLED.get(k, v) for k, v in environment.items() if k not in ephemeral}
    )


def _check_interpreters(
    environment: Mapping[str, str], roots: Mapping[str, Path]
) -> None:
    for key, kind in _INSTALLED.items():
        if key == "NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON" and key not in environment:
            continue
        if environment.get(key) != str(roots[kind] / "bin/python"):
            raise ValueError("worker environment differs from installed wheel pair")


def _ordinary(path: Path) -> dict[str, object]:
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"origin input is not an ordinary file: {path}")
    digest = file_sha256(path)
    after = path.lstat()
    identity = (
        info.st_dev,
        info.st_ino,
        info.st_size,
        info.st_mtime_ns,
        info.st_ctime_ns,
    )
    if identity != (
        after.st_dev,
        after.st_ino,
        after.st_size,
        after.st_mtime_ns,
        after.st_ctime_ns,
    ):
        raise ValueError(f"origin input changed while reading: {path}")
    return {"path": str(path.absolute()), "identity": list(identity), "sha256": digest}


def _tree(path: Path) -> str:
    """Bind actual installed and tool payloads, including executable links."""
    if path.is_symlink() or not path.is_dir():
        raise ValueError("runtime root must be an ordinary directory")
    rows: list[object] = []
    directories: list[tuple[Path, os.stat_result]] = []

    def fail(error: OSError) -> None:
        raise error

    for directory, names, files in os.walk(path, followlinks=False, onerror=fail):
        base = Path(directory)
        names.sort()
        files.sort()
        info = base.lstat()
        directories.append((base, info))
        rows.append(
            (base.relative_to(path).as_posix(), "directory", stat.S_IMODE(info.st_mode))
        )
        for name in sorted(names):
            linked = base / name
            if linked.is_symlink():
                target = linked.resolve(strict=True)
                if not target.is_relative_to(path.resolve(strict=True)):
                    raise ValueError("runtime directory link escapes its bound tree")
                rows.append(
                    (
                        linked.relative_to(path).as_posix(),
                        "directory-symlink",
                        os.readlink(linked),
                        target.relative_to(path.resolve(strict=True)).as_posix(),
                    )
                )
                names.remove(name)
        for name in sorted(files):
            current = base / name
            relative = current.relative_to(path).as_posix()
            if current.is_symlink():
                target = current.resolve(strict=True)
                rows.append(
                    (relative, "symlink", os.readlink(current), _ordinary(target))
                )
            else:
                rows.append((relative, "file", _ordinary(current)))
    for base, before in directories:
        after = base.lstat()
        if (before.st_dev, before.st_ino, before.st_mtime_ns, before.st_ctime_ns) != (
            after.st_dev,
            after.st_ino,
            after.st_mtime_ns,
            after.st_ctime_ns,
        ):
            raise ValueError("runtime tree changed while binding")
    return _digest(rows)


def _private_directory(path: Path) -> None:
    info = path.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError("origin store must be an owned private directory")


def _runner_roots() -> tuple[Path, Path]:
    from devtools.checks.pytest_resume_execution import python_installation_root

    return Path(sys.prefix).resolve(strict=True), python_installation_root(
        Path(sys.base_prefix)
    )


def _check_bytecode(path: Path, package: Path, sources: Mapping[str, bytes]) -> None:
    """Accept interpreter-generated caches only when they compile the wheel source."""
    try:
        source = Path(importlib.util.source_from_cache(str(path)))
        relative = source.relative_to(package.parent).as_posix()
        data = sources[relative]
        choices = {
            Path(importlib.util.cache_from_source(str(source), optimization="")): 0,
            Path(importlib.util.cache_from_source(str(source), optimization="1")): 1,
            Path(importlib.util.cache_from_source(str(source), optimization="2")): 2,
        }
        optimization = choices[path]
        if path.stat().st_size > max(1_000_000, 16 * len(data) + 65_536):
            raise ValueError("oversized bytecode")
        raw = path.read_bytes()
        if len(raw) < 16 or raw[:4] != importlib.util.MAGIC_NUMBER:
            raise ValueError("invalid bytecode header")
        flags = int.from_bytes(raw[4:8], "little")
        if flags == 0:
            if (
                int.from_bytes(raw[8:12], "little")
                != int(source.stat().st_mtime) & 0xFFFFFFFF
                or int.from_bytes(raw[12:16], "little") != len(data) & 0xFFFFFFFF
            ):
                raise ValueError("stale bytecode")
        elif flags in (1, 3):
            if raw[8:16] != importlib.util.source_hash(data):
                raise ValueError("stale bytecode")
        else:
            raise ValueError("invalid bytecode flags")
        code = marshal.loads(raw[16:])
        if not isinstance(code, types.CodeType):
            raise ValueError("invalid bytecode payload")
        expected = compile(
            data, code.co_filename, "exec", dont_inherit=True, optimize=optimization
        )
        if marshal.dumps(expected) != raw[16:]:
            raise ValueError("bytecode differs from wheel source")
    except (
        KeyError,
        OSError,
        ValueError,
        TypeError,
        EOFError,
        SyntaxError,
        OverflowError,
    ) as exc:
        raise ValueError(f"invalid installed package bytecode: {path}") from exc


def _wheel_installed(wheel: Path, environment: Path) -> None:
    sites = tuple((environment / "lib").glob("python*/site-packages"))
    if len(sites) != 1 or sites[0].is_symlink():
        raise ValueError("installed wheel environment has no unique site-packages")
    package = sites[0] / "number_compiler"
    if package.is_symlink() or not package.is_dir():
        raise ValueError("installed package is not an ordinary directory")
    sources = wheel_package_bytes(wheel)
    for name, data in sources.items():
        path = sites[0] / name
        if path.is_symlink() or not path.is_file() or path.read_bytes() != data:
            raise ValueError("installed package differs from wheel")
    allowed_dirs = {package}
    for name in sources:
        parent = (sites[0] / name).parent
        while parent != package:
            allowed_dirs.add(parent)
            parent = parent.parent

    def fail(error: OSError) -> None:
        raise error

    for directory, names, files in os.walk(package, followlinks=False, onerror=fail):
        base = Path(directory)
        for name in names:
            child = base / name
            if child.is_symlink() or (
                child not in allowed_dirs and name != "__pycache__"
            ):
                raise ValueError("unexpected installed package directory")
        for name in files:
            path = base / name
            if path.is_symlink():
                raise ValueError("installed package contains a link")
            if path.relative_to(sites[0]).as_posix() not in sources:
                _check_bytecode(path, package, sources)


@dataclass(frozen=True)
class OriginContext:
    repository: Path
    run_root: Path
    source: Mapping[str, object]
    policy: Mapping[str, int]
    wheels: tuple[dict[str, object], ...]
    runtime_roots: tuple[tuple[str, Path, str], ...]
    tool_versions: tuple[tuple[str, str], ...]
    base_environment_digest: str
    durable: bool = False
    durable_run: EvidenceRun | None = None


def capture_origin_context(
    repository: Path,
    run_root: Path,
    *,
    wheels: tuple[Path, Path],
    runtime_roots: Mapping[str, Path],
    tool_versions: Mapping[str, str],
    base_environment: Mapping[str, str],
    durable: bool = False,
    durable_run: EvidenceRun | None = None,
) -> OriginContext:
    """Snapshot trusted inputs before any collection or shard is launched."""
    if durable:
        from devtools.checks.durable_receipts import require_durable_receipt_root

        require_durable_receipt_root(run_root, repository)
        if durable_run is None or not durable_run.durable:
            raise ValueError("durable shards require their live run owner")
        if not run_root.is_relative_to(durable_run.path):
            raise ValueError("durable shard root is outside its run")
    if run_root.is_symlink():
        raise ValueError("invalid shard run root")
    repository = repository.resolve(strict=True)
    run_root = run_root.resolve(strict=True)
    if not run_root.is_dir() or run_root.stat().st_uid != os.geteuid():
        raise ValueError("invalid shard run root")
    source = git_source(repository)
    if source.dirty:
        raise ValueError("origin requires a clean exact source")
    if set(runtime_roots) != {"runner", "native", "pure", "toolchain"}:
        raise ValueError("runner, native, pure and toolchain roots are required")
    _check_interpreters(base_environment, runtime_roots)
    actual_runner, actual_toolchain = _runner_roots()
    if (
        runtime_roots["runner"].resolve(strict=True) != actual_runner
        or runtime_roots["toolchain"].resolve(strict=True) != actual_toolchain
    ):
        raise ValueError("runner or base Python runtime does not match this process")
    for name in ("native", "pure"):
        env = runtime_roots[name]
        if not (env / "pyvenv.cfg").is_file() or not (env / "bin/python").is_file():
            raise ValueError("installed wheel environment is not a Python venv")
    if (
        not tool_versions
        or not base_environment
        or any(not k or not v for k, v in tool_versions.items())
    ):
        raise ValueError("missing tool versions or worker environment")
    if dict(tool_versions) != observe_tool_versions(repository):
        raise ValueError("tool version observations do not match the runner")
    validate_wheel_contents(
        wheels[0], repository / "src", extensions=tuple(EXTENSION_FLAGS)
    )
    validate_wheel_contents(wheels[1], repository / "src", extensions=())
    _wheel_installed(wheels[0], runtime_roots["native"])
    _wheel_installed(wheels[1], runtime_roots["pure"])
    wheel_records = tuple(_ordinary(path.absolute()) for path in wheels)
    if len({str(row["path"]) for row in wheel_records}) != 2:
        raise ValueError("native and pure wheels must be distinct")
    roots = tuple(
        (name, path.absolute(), _tree(path.absolute()))
        for name, path in sorted(runtime_roots.items())
    )
    if git_source(repository) != source:
        raise ValueError("source changed while binding runtime")
    return OriginContext(
        repository,
        run_root,
        source.as_dict(),
        evidence_limits(),
        wheel_records,
        roots,
        tuple(sorted(tool_versions.items())),
        _base_environment(base_environment),
        durable,
        durable_run,
    )


def _current(context: OriginContext) -> None:
    if context.durable:
        from devtools.checks.durable_receipts import require_durable_receipt_root

        require_durable_receipt_root(context.run_root, context.repository)
    if (
        git_source(context.repository).as_dict() != context.source
        or context.source.get("git_dirty") is not False
    ):
        raise ValueError("origin source changed")
    if context.policy != evidence_limits():
        raise ValueError("origin policy changed")
    if dict(context.tool_versions) != observe_tool_versions(context.repository):
        raise ValueError("runner tool versions changed")
    for wheel in context.wheels:
        if _ordinary(Path(str(wheel["path"]))) != wheel:
            raise ValueError("origin wheel changed")
    for _name, root, expected in context.runtime_roots:
        if _tree(root) != expected:
            raise ValueError("origin installed environment or toolchain changed")


def _store(context: OriginContext) -> Path:
    if context.durable:
        from devtools.checks.durable_receipts import require_durable_receipt_root

        require_durable_receipt_root(context.run_root, context.repository)
    store = context.run_root / "shard-origins"
    if context.durable:
        owner = context.durable_run
        if owner is None:
            raise ValueError("durable origin store has no owner")
        owner.ensure_durable_directory(store.relative_to(owner.path).as_posix())
    elif not store.exists():
        store.mkdir(mode=0o700)
    _private_directory(store)
    return store


def _attempt(context: OriginContext, attempt: Path) -> Path:
    if attempt.is_symlink() or attempt.parent.resolve(strict=True) != context.run_root:
        raise ValueError("attempt must be an immediate owned run child")
    result = attempt.resolve(strict=True)
    info = result.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.geteuid():
        raise ValueError("attempt is not an owned directory")
    return result


def _command(attempt: Path, shard: Shard | None) -> tuple[str, ...]:
    files = (
        ("tests",)
        if shard is None
        else tuple(dict.fromkeys(node.partition("::")[0] for node, _ in shard.nodes))
    )
    extra = (
        ("--collect-only", COLLECTION_OPTION, str(attempt / "nodes.json"))
        if shard is None
        else (SHARD_OPTION, str(attempt / "selection.json"))
    )
    return (
        *pytest_command(attempt, "all", files, VALIDATION_MARK),
        "-p",
        PARTITION_PLUGIN,
        "-o",
        f"cache_dir={attempt / 'pytest-cache'}",
        *extra,
    )


@dataclass(frozen=True)
class OriginTicket:
    context: OriginContext
    attempt: Path
    shard: Shard | None
    command: tuple[str, ...]
    environment_digest: str
    selection: dict[str, object] | None
    collection: dict[str, object] | None
    plan: dict[str, object] | None


def begin_origin(
    context: OriginContext,
    attempt: Path,
    command: tuple[str, ...],
    environment: Mapping[str, str],
    *,
    shard: Shard | None = None,
    collection: Path | None = None,
    plan: Path | None = None,
    scratch: bool = False,
) -> OriginTicket:
    """Run from the executor's pre-launch hook, after durable selection creation."""
    _current(context)
    if scratch:
        if not context.durable or attempt.is_symlink():
            raise ValueError("scratch attempt requires a durable run")
        info = attempt.lstat()
        if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.geteuid():
            raise ValueError("scratch attempt is not an owned directory")
        os.chmod(attempt, 0o700)
    else:
        attempt = _attempt(context, attempt)
    if command != _command(attempt, shard):
        raise ValueError("pytest command differs from canonical selection")
    if _base_environment(environment) != context.base_environment_digest:
        raise ValueError("worker base environment changed")
    if any(key in environment for key in FORBIDDEN_OVERRIDE_ENV):
        raise ValueError("worker pytest overrides are not allowed")
    token = environment.get(PYTEST_RUNNER_ENV, "")
    try:
        if len(token) != 32 or UUID(hex=token).hex != token.lower():
            raise ValueError("invalid runner token")
    except ValueError as error:
        raise ValueError("invalid runner token") from error
    if (
        environment.get("PYTHONPATH") != str(context.repository / "src")
        or environment.get("NUMBER_COMPILER_ACCEPTANCE_ROOT") != str(context.repository)
        or environment.get("PYTEST_DISABLE_PLUGIN_AUTOLOAD") != "1"
        or environment.get("PYTHONDONTWRITEBYTECODE") != "1"
        or environment.get(PROVENANCE_MODE_ENV) != "acceptance"
    ):
        raise ValueError("worker acceptance environment is incomplete")
    if shard is not None and (
        environment.get(SHARD_MODE_ENV) != shard.mode
        or environment.get(ACTIVE_TEST_ENV) != str(attempt / "active-test")
    ):
        raise ValueError("worker lane or watchdog differs")
    if environment.get("PYTHONPATH") != str(
        context.repository / "src"
    ) or environment.get("NUMBER_COMPILER_ACCEPTANCE_ROOT") != str(context.repository):
        raise ValueError("worker environment is not bound to source")
    _check_interpreters(environment, {k: p for k, p, _ in context.runtime_roots})
    selection = None
    bound_collection = None
    bound_plan = None
    if shard is None:
        if (
            collection is not None
            or plan is not None
            or (attempt / "nodes.json").exists()
        ):
            raise ValueError("collection attempt is not fresh")
    else:
        if collection is None or plan is None:
            raise ValueError("shard requires a runner-issued collection and plan")
        verify_collection_origin(context, collection)
        planned = verify_plan_origin(context, collection, plan)
        if shard not in planned:
            raise ValueError("shard is not in the sealed plan")
        if read_nodes(attempt / "selection.json") != shard.nodes:
            raise ValueError("selection differs from planned shard")
        if not set(shard.nodes) <= set(read_nodes(collection)):
            raise ValueError("shard selection is outside collection")
        selection = _ordinary(attempt / "selection.json")
        bound_collection = _ordinary(collection)
        bound_plan = _ordinary(plan)
    return OriginTicket(
        context,
        attempt,
        shard,
        command,
        _digest(dict(environment)),
        selection,
        bound_collection,
        bound_plan,
    )


def _context_digest(context: OriginContext) -> str:
    return _digest(
        {
            "source": context.source,
            **({"durable": True} if context.durable else {}),
            "policy": context.policy,
            "platform": [
                sys.platform,
                platform.machine(),
                sysconfig.get_platform(),
                sys.implementation.cache_tag,
            ],
            "wheels": [
                {"kind": kind, "sha256": wheel["sha256"]}
                for kind, wheel in zip(("native", "pure"), context.wheels, strict=True)
            ],
            "runtime_roots": [
                (name, str(path), digest)
                for name, path, digest in context.runtime_roots
                if name in {"runner", "toolchain"}
            ],
            "versions": context.tool_versions,
            "base_environment": context.base_environment_digest,
            "repository": str(context.repository),
            "run_root": str(context.run_root),
        }
    )


def _origin_path(context: OriginContext, attempt: Path) -> Path:
    return _store(context) / (attempt.name + ".json")


def _write_origin(
    path: Path, value: Mapping[str, object], context: OriginContext
) -> None:
    if context.durable:
        from devtools.checks.durable_receipts import write_durable_receipt

        payload = (
            json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n"
        ).encode()
        write_durable_receipt(path, payload, context.repository)
        return
    payload = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags, 0o600)
    try:
        os.fchmod(fd, 0o600)
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)
    directory = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def _guard(ticket: OriginTicket, turn: CompletedTurn) -> dict[str, object]:
    payload: object = json.loads(
        (ticket.attempt / "guard.json").read_text(encoding="utf-8")
    )
    record = string_keyed_mapping(payload)
    if record is None or record != dict(turn.record):
        raise ValueError("persisted guard differs from executed turn")
    actual = asdict(turn.guard)
    if (
        record.get("result") != actual
        or any(record.get(key) != value for key, value in actual.items())
        or actual.get("outcome") != "completed"
        or actual.get("child_returncode") != 0
        or actual.get("cleanup_confirmed") is not True
        or record.get("child_started") is not True
        or record.get("command") != list(ticket.command)
        or record.get("source_before") != ticket.context.source
        or record.get("source_after") != ticket.context.source
        or record.get("policy") != ticket.context.policy
        or record.get("policy_version") != POLICY_VERSION
        or record.get("timeout_seconds") != 120
        or record.get("memory_bytes") != PYTHON_MEMORY_BYTES
        or actual.get("memory_limit_bytes") != PYTHON_MEMORY_BYTES
        or record.get("environment_sha256") != ticket.environment_digest
        or _digest(dict(turn.environment)) != ticket.environment_digest
    ):
        raise ValueError("guard result is incomplete, stale or unsuccessful")
    return dict(record)


def _finish_origin(ticket: OriginTicket, turn: CompletedTurn) -> Path:
    """Seal only a successfully retired turn issued by the actual executor."""
    context = ticket.context
    _current(context)
    _guard(ticket, turn)
    if (
        ticket.selection is not None
        and _ordinary(ticket.attempt / "selection.json") != ticket.selection
    ):
        raise ValueError("selection changed during execution")
    if ticket.collection is not None:
        collection = Path(str(ticket.collection["path"]))
        verify_collection_origin(context, collection)
        if _ordinary(collection) != ticket.collection:
            raise ValueError("collection changed during execution")
        if ticket.plan is None:
            raise ValueError("missing pre-launch plan")
        plan = Path(str(ticket.plan["path"]))
        if ticket.shard not in verify_plan_origin(context, collection, plan):
            raise ValueError("shard was removed from plan")
        if _ordinary(plan) != ticket.plan:
            raise ValueError("plan changed during execution")
    names = ["guard.json", "all.log"]
    if ticket.shard is None:
        read_nodes(ticket.attempt / "nodes.json")
        names.append("nodes.json")
        kind = "collection"
    else:
        if read_nodes(ticket.attempt / "selection.json") != ticket.shard.nodes:
            raise ValueError("executed shard selection changed")
        selected = tuple(node for node, _ in ticket.shard.nodes)
        validate_worker_junit(
            ticket.attempt / "all.xml",
            context.repository,
            selected,
            execution_mode=ticket.shard.mode,
            provenance_mode="acceptance",
        )
        validate_phases(ticket.attempt / "all.phases.jsonl", selected)
        names.extend(("selection.json", "all.xml", "all.phases.jsonl"))
        kind = "bounded-shard"
    execution_attempt = ticket.attempt
    attempt = ticket.attempt
    promotion: dict[str, object] | None = None
    if context.durable:
        from devtools.checks.artifact_promotion import snapshot_tree

        owner = context.durable_run
        if owner is None or owner.closed:
            raise ValueError("durable shard owner is no longer live")
        relative = context.run_root.relative_to(owner.path) / ticket.attempt.name
        with tempfile.TemporaryDirectory(
            prefix="number-compiler-shard-validated-"
        ) as temp:
            snapshot = Path(temp)
            destination = snapshot / relative
            destination.mkdir(parents=True, mode=0o700)
            for parent in destination.parents:
                if parent == snapshot:
                    break
                os.chmod(parent, 0o700)
            inventory = snapshot_tree(ticket.attempt, destination)
            if not set(names) <= set(inventory):
                raise ValueError("snapshot lacks required shard evidence")
            if json.loads((destination / "guard.json").read_text()) != dict(
                turn.record
            ):
                raise ValueError("snapshotted guard differs from executed turn")
            if ticket.selection is not None and (
                _ordinary(destination / "selection.json")["sha256"]
                != ticket.selection["sha256"]
            ):
                raise ValueError(
                    "snapshotted selection differs from launched selection"
                )
            if ticket.shard is None:
                read_nodes(destination / "nodes.json")
            else:
                selected = tuple(node for node, _ in ticket.shard.nodes)
                validate_worker_junit(
                    destination / "all.xml",
                    context.repository,
                    selected,
                    execution_mode=ticket.shard.mode,
                    provenance_mode="acceptance",
                )
                validate_phases(destination / "all.phases.jsonl", selected)
            promotion = owner.promote_tree(
                snapshot,
                {
                    (relative / name).as_posix(): digest
                    for name, digest in inventory.items()
                },
                turn.record,
            )
        attempt = context.run_root / ticket.attempt.name
    artifacts = [_ordinary(attempt / name) for name in names]
    record: dict[str, object] = {
        "schema": 1,
        "kind": kind,
        "authority": "bounded-execution-only",
        "context": _context_digest(context),
        "attempt": str(attempt),
        "attempt_identity": list((attempt.stat().st_dev, attempt.stat().st_ino)),
        "command": list(ticket.command),
        "environment_sha256": ticket.environment_digest,
        "selection": ticket.selection,
        "collection": ticket.collection,
        "plan": ticket.plan,
        "artifacts": artifacts,
        **(
            {"execution_attempt": str(execution_attempt), "promotion": promotion}
            if promotion
            else {}
        ),
        "shard": None
        if ticket.shard is None
        else {
            "name": ticket.shard.name,
            "mode": ticket.shard.mode,
            "nodes": ticket.shard.nodes,
        },
    }
    _current(context)
    path = _origin_path(context, attempt)
    _write_origin(path, record, context)
    return path


def _load_origin(context: OriginContext, attempt: Path, kind: str) -> dict[str, object]:
    _current(context)
    attempt = _attempt(context, attempt)
    path = _origin_path(context, attempt)
    info = path.lstat()
    if (
        not stat.S_ISREG(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o600
        or info.st_nlink != 1
    ):
        raise ValueError("missing or unsafe runner origin")
    payload: object = json.loads(path.read_text(encoding="utf-8"))
    record = string_keyed_mapping(payload)
    identity = [attempt.stat().st_dev, attempt.stat().st_ino]
    if (
        record is None
        or record.get("schema") != 1
        or record.get("kind") != kind
        or record.get("authority") != "bounded-execution-only"
        or record.get("context") != _context_digest(context)
        or record.get("attempt") != str(attempt)
        or record.get("attempt_identity") != identity
    ):
        raise ValueError("runner origin context or attempt changed")
    artifacts = record.get("artifacts")
    if not is_object_list(artifacts) or not artifacts:
        raise ValueError("runner origin has no artifacts")
    expected_names = (
        {"guard.json", "all.log", "nodes.json"}
        if kind == "collection"
        else {"guard.json", "all.log", "selection.json", "all.xml", "all.phases.jsonl"}
    )
    names: set[str] = set()
    for raw_artifact in artifacts:
        artifact = string_keyed_mapping(raw_artifact)
        if artifact is None:
            raise ValueError("invalid runner origin artifact")
        artifact_path = artifact.get("path")
        if not isinstance(artifact_path, str):
            raise ValueError("invalid runner origin artifact")
        path = Path(artifact_path)
        if path.parent != attempt or _ordinary(path) != artifact:
            raise ValueError("runner origin artifact changed")
        names.add(path.name)
    if len(artifacts) != len(names) or names != expected_names:
        raise ValueError("runner origin artifact set differs")
    if context.durable:
        promotion = string_keyed_mapping(record.get("promotion"))
        execution = record.get("execution_attempt")
        guard = string_keyed_mapping(json.loads((attempt / "guard.json").read_text()))
        if (
            promotion is None
            or not isinstance(execution, str)
            or not Path(execution).is_absolute()
            or guard is None
            or promotion.get("source") != context.source
            or promotion.get("command") != record.get("command")
            or guard.get("command") != record.get("command")
            or guard.get("source_before") != context.source
            or guard.get("source_after") != context.source
            or guard.get("outcome") != "completed"
            or guard.get("child_returncode") != 0
            or guard.get("cleanup_confirmed") is not True
        ):
            raise ValueError("promoted origin is not bound to the executed guard")
        promoted = promotion.get("artifacts")
        if not is_object_list(promoted):
            raise ValueError("promoted origin has no artifact inventory")
        prefix = (
            attempt.relative_to(context.durable_run.path)
            if context.durable_run
            else None
        )
        for item in artifacts:
            item = string_keyed_mapping(item)
            if item is None or prefix is None:
                raise ValueError("invalid promoted artifact")
            relative = (prefix / Path(str(item["path"])).name).as_posix()
            matching = [
                row
                for raw in promoted
                if (row := string_keyed_mapping(raw)) is not None
                and row.get("path") == relative
                and row.get("sha256") == item.get("sha256")
            ]
            if len(matching) != 1:
                raise ValueError("origin artifact differs from promotion inventory")
    _current(context)
    return dict(record)


def verify_collection_origin(context: OriginContext, collection: Path) -> None:
    attempt = _attempt(context, collection.parent)
    if collection != attempt / "nodes.json":
        raise ValueError("foreign collection path")
    record = _load_origin(context, attempt, "collection")
    execution = Path(str(record.get("execution_attempt", attempt)))
    if record.get("command") != list(_command(execution, None)):
        raise ValueError("collection command changed")
    read_nodes(collection)


def _plan_shards(collection: Path, plan: Path) -> tuple[Shard, ...]:
    raw: object = json.loads(plan.read_text(encoding="utf-8"))
    payload = string_keyed_mapping(raw)
    if payload is None or set(payload) != {"weights", "shards"}:
        raise ValueError("invalid bounded plan")
    raw_weights = string_keyed_mapping(payload["weights"])
    if raw_weights is None:
        raise ValueError("invalid bounded plan weights")
    weights: dict[str, int] = {}
    for key, value in raw_weights.items():
        if type(value) is not int:
            raise ValueError("invalid bounded plan weights")
        weights[key] = value
    shards = bounded_shards(read_nodes(collection), weights)
    expected = [
        {
            "name": shard.name,
            "mode": shard.mode,
            "nodes": [list(node) for node in shard.nodes],
        }
        for shard in shards
    ]
    if payload["shards"] != expected:
        raise ValueError("bounded plan differs from deterministic partition")
    return shards


def issue_plan_origin(context: OriginContext, collection: Path, plan: Path) -> Path:
    """Seal a recomputed plan only after authenticating its full collection."""
    _current(context)
    verify_collection_origin(context, collection)
    if plan.is_symlink() or plan.parent.resolve(strict=True) != context.run_root:
        raise ValueError("plan must be a direct run child")
    _plan_shards(collection, plan)
    value = {
        "schema": 1,
        "kind": "plan",
        "context": _context_digest(context),
        "collection": _ordinary(collection),
        "plan": _ordinary(plan),
    }
    _current(context)
    path = _store(context) / ("plan-" + plan.name + ".json")
    _write_origin(path, value, context)
    return path


def verify_plan_origin(
    context: OriginContext, collection: Path, plan: Path
) -> tuple[Shard, ...]:
    _current(context)
    verify_collection_origin(context, collection)
    if plan.is_symlink() or plan.parent.resolve(strict=True) != context.run_root:
        raise ValueError("foreign bounded plan")
    path = _store(context) / ("plan-" + plan.name + ".json")
    info = path.lstat()
    if (
        not stat.S_ISREG(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o600
        or info.st_nlink != 1
    ):
        raise ValueError("missing or unsafe plan origin")
    value = json.loads(path.read_text(encoding="utf-8"))
    expected = {
        "schema": 1,
        "kind": "plan",
        "context": _context_digest(context),
        "collection": _ordinary(collection),
        "plan": _ordinary(plan),
    }
    if value != expected:
        raise ValueError("bounded plan or collection changed")
    return _plan_shards(collection, plan)


def verify_shard_origin(context: OriginContext, attempt: Path, shard: Shard) -> None:
    attempt = _attempt(context, attempt)
    record = _load_origin(context, attempt, "bounded-shard")
    expected = {
        "name": shard.name,
        "mode": shard.mode,
        "nodes": [list(node) for node in shard.nodes],
    }
    execution = Path(str(record.get("execution_attempt", attempt)))
    if record.get("shard") != expected or record.get("command") != list(
        _command(execution, shard)
    ):
        raise ValueError("shard origin differs from expected selection")
    if read_nodes(attempt / "selection.json") != shard.nodes:
        raise ValueError("shard selection changed")
    collection = string_keyed_mapping(record.get("collection"))
    if collection is None or not isinstance(collection.get("path"), str):
        raise ValueError("shard has no bound collection")
    collection_name = collection["path"]
    assert isinstance(collection_name, str)
    collection_path = Path(collection_name)
    verify_collection_origin(context, collection_path)
    if _ordinary(collection_path) != collection:
        raise ValueError("shard collection changed")
    plan = string_keyed_mapping(record.get("plan"))
    if plan is None or not isinstance(plan.get("path"), str):
        raise ValueError("shard has no bound plan")
    plan_name = plan["path"]
    assert isinstance(plan_name, str)
    plan_path = Path(plan_name)
    if _ordinary(plan_path) != plan or shard not in verify_plan_origin(
        context, collection_path, plan_path
    ):
        raise ValueError("shard plan changed")


def run_collection_with_origin(
    context: OriginContext, attempt: Path, *, environment: Mapping[str, str]
) -> tuple[CompletedTurn, Path]:
    """Execute the real guarded collection and seal its successful retirement."""
    from devtools.checks.pytest_resume_execution import run_collection_turn

    if attempt.parent.resolve(strict=True) != context.run_root or attempt.is_symlink():
        raise ValueError("collection attempt must be a direct run child")
    attempt = context.run_root / attempt.name
    scratch_root = (
        Path(tempfile.mkdtemp(prefix="number-compiler-shard-"))
        if context.durable
        else None
    )
    execution_attempt = scratch_root / attempt.name if scratch_root else attempt
    tickets: list[OriginTicket] = []

    def capture(path: Path, command: tuple[str, ...], env: Mapping[str, str]) -> None:
        tickets.append(
            begin_origin(context, path, command, env, scratch=context.durable)
        )

    result = run_collection_turn(
        context.repository,
        execution_attempt,
        environment=environment,
        prelaunch=capture,
    )
    if len(tickets) != 1:
        raise ValueError("collection prelaunch was not uniquely bound")
    origin = _finish_origin(tickets[0], result)
    if scratch_root is not None:
        import shutil

        shutil.rmtree(scratch_root)
    return result, origin


def run_shard_with_origin(
    context: OriginContext,
    attempt: Path,
    shard: Shard,
    *,
    environment: Mapping[str, str],
    collection: Path,
    plan: Path,
) -> tuple[CompletedTurn, Path]:
    """Execute one real guarded shard, then seal only its successful retirement."""
    from devtools.checks.pytest_resume_execution import run_shard_turn

    if attempt.parent.resolve(strict=True) != context.run_root or attempt.is_symlink():
        raise ValueError("shard attempt must be a direct run child")
    attempt = context.run_root / attempt.name
    scratch_root = (
        Path(tempfile.mkdtemp(prefix="number-compiler-shard-"))
        if context.durable
        else None
    )
    execution_attempt = scratch_root / attempt.name if scratch_root else attempt
    tickets: list[OriginTicket] = []

    def capture(path: Path, command: tuple[str, ...], env: Mapping[str, str]) -> None:
        tickets.append(
            begin_origin(
                context,
                path,
                command,
                env,
                shard=shard,
                collection=collection,
                plan=plan,
                scratch=context.durable,
            )
        )

    result = run_shard_turn(
        context.repository,
        execution_attempt,
        shard,
        environment=environment,
        prelaunch=capture,
    )
    if len(tickets) != 1:
        raise ValueError("shard prelaunch was not uniquely bound")
    origin = _finish_origin(tickets[0], result)
    if scratch_root is not None:
        import shutil

        shutil.rmtree(scratch_root)
    return result, origin


# Public entry points for the release seal owner.
origin_context_digest = _context_digest
check_origin_current = _current
origin_path = _origin_path

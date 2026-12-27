"""Lease and retire private, reproducible package-build staging trees."""

from __future__ import annotations

import fcntl
import json
import os
import shutil
import stat
import tempfile
from dataclasses import dataclass
from pathlib import Path
from uuid import UUID, uuid4

from devtools.checks.durable_receipts import ensure_private_run_store
from devtools.checks.process_guard import process_snapshot
from devtools.maintenance.process_usage import paths_in_use
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def _registry(repository: Path) -> Path:
    path = ensure_private_run_store(repository).parent / "package-scratch"
    path.mkdir(mode=0o700, exist_ok=True)
    info = path.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
        or path.resolve() != path
    ):
        raise ValueError("unsafe package scratch registry")
    return path


def _write(fd: int, record: dict[str, object]) -> None:
    data = (json.dumps(record, sort_keys=True) + "\n").encode()
    os.lseek(fd, 0, os.SEEK_END)
    while data:
        written = os.write(fd, data)
        if written <= 0:
            raise OSError("short package scratch receipt write")
        data = data[written:]
    os.fsync(fd)


def _retire(path: Path, record: dict[str, object]) -> None:
    try:
        info = path.lstat()
    except FileNotFoundError:
        return
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
        or [info.st_dev, info.st_ino] != record.get("identity")
    ):
        raise ValueError("package scratch directory was replaced or exposed")

    def inaccessible(error: OSError) -> None:
        raise error

    entries = allocated = 0
    for parent, directories, files in os.walk(
        path, onerror=inaccessible, followlinks=False
    ):
        for name in (*directories, *files):
            item = (Path(parent) / name).lstat()
            entries += 1
            allocated += item.st_blocks * 512
    current = path.lstat()
    if (info.st_dev, info.st_ino) != (current.st_dev, current.st_ino):
        raise ValueError("package scratch changed during accounting")
    shutil.rmtree(path)
    try:
        path.lstat()
    except FileNotFoundError:
        record["storage"] = {
            "before_entries": entries,
            "before_allocated_bytes": allocated,
            "after_entries": 0,
            "after_allocated_bytes": 0,
        }
        return
    raise ValueError("disposable package staging survived cleanup")


@dataclass
class PackageScratch:
    path: Path
    fd: int
    record: dict[str, object]

    def bind_guard(self, run: Path, kind: str) -> dict[str, object]:
        if kind not in ("native", "pure"):
            raise ValueError("invalid package scratch kind")
        info = run.lstat()
        if not stat.S_ISDIR(info.st_mode) or run.resolve(strict=True) != run:
            raise ValueError("invalid package scratch run")
        binding: dict[str, object] = {
            "generation": uuid4().hex,
            "scratch": str(self.path),
            "identity": self.record["identity"],
            "run": run.name,
            "run_identity": [info.st_dev, info.st_ino],
            "kind": kind,
        }
        self.record["binding"] = binding
        self.record["status"] = "bound"
        _write(self.fd, self.record)
        return binding

    def close(self, *, safe: bool) -> None:
        try:
            if safe:
                self.record["status"] = "finalized"
                _write(self.fd, self.record)
                _retire(self.path, self.record)
                self.record["status"] = "retired"
                _write(self.fd, self.record)
        finally:
            os.close(self.fd)


def _unreviewed_store_reference(
    store: Path, run: Path, scratch: Path, marker: Path, guard: Path
) -> bool:
    """Bounded inspection of other regular store files, including binary payloads."""
    needles = (os.fsencode(scratch), os.fsencode(scratch.name))
    examined = 0
    total = 0

    def inaccessible(error: OSError) -> None:
        raise error

    for directory, dirs, files in os.walk(
        store, followlinks=False, onerror=inaccessible
    ):
        parent = Path(directory)
        dirs[:] = [name for name in dirs if parent / name != scratch]
        examined += len(dirs)
        if examined > 10000:
            return True
        for name in files:
            file = parent / name
            if file in (marker, guard, run / "manifest.json"):
                continue
            examined += 1
            if examined > 10000:
                return True
            info = file.lstat()
            if stat.S_ISLNK(info.st_mode):
                continue  # The canonical dependency inspector checks links.
            if not stat.S_ISREG(info.st_mode) or info.st_size > 16 * 1024 * 1024:
                return True
            total += info.st_size
            if total > 16 * 1024 * 1024:
                return True
            fd = os.open(file, os.O_RDONLY | os.O_NOFOLLOW)
            try:
                opened = os.fstat(fd)
                if (opened.st_dev, opened.st_ino, opened.st_size) != (
                    info.st_dev,
                    info.st_ino,
                    info.st_size,
                ):
                    return True
                with os.fdopen(os.dup(fd), "rb") as stream:
                    content = stream.read(info.st_size + 1)
                after = os.fstat(fd)
                visible = file.lstat()
                if (visible.st_dev, visible.st_ino) != (opened.st_dev, opened.st_ino):
                    return True
                if len(content) != info.st_size or (
                    opened.st_size,
                    opened.st_mtime_ns,
                ) != (after.st_size, after.st_mtime_ns):
                    return True
                if any(needle in content for needle in needles):
                    return True
            finally:
                os.close(fd)
    return False


def _failed_guard_allows_recovery(
    registry: Path, path: Path, binding: dict[str, object]
) -> bool:
    """Admit only a failed, cleaned package child with no later consumer."""
    from devtools.maintenance.installed_payload_retirement import receipt_dependencies

    name = binding.get("run")
    kind = binding.get("kind")
    generation = binding.get("generation")
    identity = binding.get("run_identity")
    if (
        set(binding)
        != {"generation", "scratch", "identity", "run", "run_identity", "kind"}
        or type(name) is not str
        or name in ("", ".", "..")
        or Path(name).name != name
        or kind not in ("native", "pure")
        or type(generation) is not str
        or len(generation) != 32
        or UUID(hex=generation).hex != generation
        or not is_object_list(identity)
        or len(identity) != 2
        or any(type(item) is not int for item in identity)
    ):
        return False
    run = registry.parent / "runs" / name
    try:
        info = run.lstat()
        if (
            not stat.S_ISDIR(info.st_mode)
            or info.st_uid != os.geteuid()
            or stat.S_IMODE(info.st_mode) != 0o700
            or [info.st_dev, info.st_ino] != identity
            or run.resolve(strict=True) != run
        ):
            return False
        receipt_identities: dict[str, tuple[int, int, int, int]] = {}
        directory = os.open(run, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            opened = os.fstat(directory)
            if [opened.st_dev, opened.st_ino] != identity:
                return False

            def read_receipt(filename: str) -> object:
                fd = os.open(filename, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
                try:
                    before = os.fstat(fd)
                    if (
                        not stat.S_ISREG(before.st_mode)
                        or before.st_uid != os.geteuid()
                        or before.st_nlink != 1
                        or before.st_size > 8 * 1024 * 1024
                    ):
                        raise ValueError("unsafe package guard receipt")
                    with os.fdopen(os.dup(fd), "rb") as stream:
                        data = stream.read(8 * 1024 * 1024 + 1)
                    after = os.fstat(fd)
                    if len(data) > 8 * 1024 * 1024 or (
                        before.st_dev,
                        before.st_ino,
                        before.st_size,
                        before.st_mtime_ns,
                    ) != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
                        raise ValueError("package guard receipt changed")
                    receipt_identities[filename] = (
                        after.st_dev,
                        after.st_ino,
                        after.st_size,
                        after.st_mtime_ns,
                    )
                    return json.loads(data)
                finally:
                    os.close(fd)

            manifest = string_keyed_mapping(read_receipt("manifest.json"))
            guard = string_keyed_mapping(read_receipt("package-" + kind + ".json"))
        finally:
            os.close(directory)
        if manifest is None or guard is None:
            return False
        steps = manifest.get("steps")
        mode = "--all-native-extensions" if kind == "native" else "--pure-python"
        command = guard.get("command")
        proof_generation = guard.get("proof_generation")
        from devtools.checks.validation_policy import POLICY_VERSION, PYTHON_COMMAND

        if (
            manifest.get("outcome") not in ("failed", "interrupted")
            or manifest.get("cacheable") is not False
            or manifest.get("reusable") is not False
            or manifest.get("acceptance_verified") is not False
            or manifest.get("durable_receipts") is not True
            or manifest.get("evidence_mode") != "acceptance"
            or type(manifest.get("git_source_before")) is not dict
            or guard.get("git_source_before") != manifest.get("git_source_before")
            or guard.get("git_source_after") != manifest.get("git_source_before")
            or guard.get("git_state_stable_for_mode") is not True
            or guard.get("git_revision_stable") is not True
            or not is_object_list(steps)
            or not steps
            or steps[-1] != guard
            or guard.get("name") != "package-" + kind
            or guard.get("package_scratch") != binding
            or guard.get("process_outcome") != "child_failed"
            or guard.get("outcome") != "child_failed"
            or type(guard.get("child_returncode")) is not int
            or guard["child_returncode"] == 0
            or guard.get("cleanup_confirmed") is not True
            or guard.get("evidence_mode") != "acceptance"
            or guard.get("policy_version") != POLICY_VERSION
            or guard.get("timeout_seconds") != PYTHON_COMMAND.timeout_seconds
            or guard.get("memory_bytes") != PYTHON_COMMAND.memory_bytes
            or type(proof_generation) is not str
            or len(proof_generation) != 32
            or UUID(hex=proof_generation).hex != proof_generation
            or not is_object_list(command)
            or len(command) < 6
            or type(command[0]) is not str
            or not Path(command[0]).is_absolute()
            or command[1:4] != ["-m", "devtools.checks.package_release", mode]
            or command[4:-2] not in ([], ["--retain-installation"])
            or command[-2:] != ["--output-dir", str(path / ("package-" + kind))]
        ):
            return False
        if paths_in_use(path) or paths_in_use(run):
            return False
        marker = registry / (path.name + ".json")
        receipt_dependencies(registry.parent, run, path, owned_marker=marker)
        guard_path = run / ("package-" + kind + ".json")
        if _unreviewed_store_reference(registry.parent, run, path, marker, guard_path):
            return False
        if paths_in_use(path) or paths_in_use(run):
            return False
        after = run.lstat()
        if [after.st_dev, after.st_ino] != identity:
            return False
        for filename, expected in receipt_identities.items():
            visible = (run / filename).lstat()
            if (
                not stat.S_ISREG(visible.st_mode)
                or (
                    visible.st_dev,
                    visible.st_ino,
                    visible.st_size,
                    visible.st_mtime_ns,
                )
                != expected
            ):
                return False
        return True
    except (OSError, ValueError, TypeError):
        return False


def _owner_present(pid: int, started: str | None) -> bool:
    current = process_snapshot().get(pid)
    return current is not None and (
        not current.start_time or not started or current.start_time == started
    )


def recover_package_scratch(repository: Path) -> None:
    """Finish only recorded, finalized trees without a live owner lease."""
    registry = _registry(repository)
    for marker in registry.glob("package-*.json"):
        try:
            fd = os.open(marker, os.O_RDWR | os.O_NOFOLLOW)
        except FileNotFoundError:
            continue
        try:
            info = os.fstat(fd)
            if (
                not stat.S_ISREG(info.st_mode)
                or info.st_uid != os.geteuid()
                or info.st_nlink != 1
                or stat.S_IMODE(info.st_mode) != 0o600
            ):
                raise ValueError("unsafe package scratch receipt")
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                continue
            os.lseek(fd, 0, os.SEEK_SET)
            data = os.read(fd, 8193)
            if len(data) > 8192 or b"\n" not in data:
                raise ValueError("invalid package scratch receipt")
            complete = data[: data.rfind(b"\n") + 1]
            history: list[dict[str, object]] = []
            for line in complete.splitlines():
                row = string_keyed_mapping(json.loads(line))
                if row is None:
                    raise ValueError("invalid package scratch history")
                history.append(dict(row))
            name = marker.stem
            if not history:
                raise ValueError("invalid package scratch history")
            identity = history[0].get("identity")
            if (
                not is_object_list(identity)
                or len(identity) != 2
                or any(type(value) is not int for value in identity)
            ):
                raise ValueError("invalid package scratch identity")
            owner_pid: int | None = None
            owner_start: str | None = None
            states: tuple[str, ...]
            version = history[0].get("version")
            fixed: dict[str, object]
            if version == 1:
                states = ("active", "finalized", "retired")
                fixed = dict(name=name, identity=identity, version=1)
            elif version == 2:
                states = ("prepared", "active", "finalized", "retired")
                owner = string_keyed_mapping(history[0].get("owner"))
                pid = owner.get("pid") if owner else None
                if (
                    owner is None
                    or set(owner) != {"pid", "start_time"}
                    or type(pid) is not int
                    or pid <= 1
                    or type(owner.get("start_time")) is not str
                    or not owner["start_time"]
                ):
                    raise ValueError("invalid package scratch owner")
                owner_pid = pid
                owner_start = str(owner["start_time"])
                fixed = dict(name=name, identity=identity, owner=owner, version=2)
            else:
                raise ValueError("invalid package scratch version")
            if (
                version == 2
                and len(history) > 1
                and history[1].get("status") == "finalized"
            ):
                states = ("prepared", "finalized", "retired")
            bound = (
                version == 2
                and len(history) > 2
                and history[2].get("status") == "bound"
            )
            if bound:
                states = ("prepared", "active", "bound", "finalized", "retired")
            if len(history) > len(states):
                raise ValueError("invalid package scratch history")
            binding_map = (
                string_keyed_mapping(history[2].get("binding")) if bound else None
            )
            binding = dict(binding_map) if binding_map is not None else None
            if bound and binding is None:
                raise ValueError("invalid package scratch binding")
            for index, (record, state) in enumerate(zip(history, states, strict=False)):
                expected = dict(fixed, status=state)
                if bound and index >= 2:
                    expected["binding"] = binding
                if state == "retired" and "storage" in record:
                    usage = string_keyed_mapping(record["storage"])
                    if (
                        usage is None
                        or set(usage)
                        != {
                            "before_entries",
                            "before_allocated_bytes",
                            "after_entries",
                            "after_allocated_bytes",
                        }
                        or any(
                            type(n) is not int
                            or n < 0
                            or (key.startswith("after_") and n != 0)
                            for key, n in usage.items()
                        )
                    ):
                        raise ValueError("invalid package scratch accounting")
                    expected["storage"] = usage
                if record != expected:
                    raise ValueError("invalid package scratch receipt")
            record = history[-1]
            if len(complete) != len(data):
                os.ftruncate(fd, len(complete))
            if record["status"] == "prepared":
                # No caller has received this path: active is fsynced before return.
                # Do not infer child death for any already-exposed tree.
                if owner_pid is None or _owner_present(owner_pid, owner_start):
                    continue
                path = registry / name
                info = path.lstat()
                if (
                    not stat.S_ISDIR(info.st_mode)
                    or info.st_uid != os.geteuid()
                    or stat.S_IMODE(info.st_mode) != 0o700
                    or [info.st_dev, info.st_ino] != identity
                    or any(path.iterdir())
                ):
                    raise ValueError("unexposed package scratch is not empty or owned")
                if paths_in_use(path):
                    continue
                record["status"] = "finalized"
                _write(fd, record)
            if record["status"] == "bound":
                path = registry / name
                if (
                    owner_pid is None
                    or _owner_present(owner_pid, owner_start)
                    or binding is None
                    or binding.get("scratch") != str(path)
                    or binding.get("identity") != identity
                    or not _failed_guard_allows_recovery(registry, path, binding)
                ):
                    continue
                visible = marker.lstat()
                if (visible.st_dev, visible.st_ino) != (info.st_dev, info.st_ino):
                    raise ValueError("package scratch receipt was replaced")
                record["status"] = "finalized"
                _write(fd, record)
            if record["status"] == "finalized":
                _retire(registry / name, record)
                record["status"] = "retired"
                _write(fd, record)
        finally:
            os.close(fd)


def claim_package_scratch(repository: Path) -> PackageScratch:
    recover_package_scratch(repository)
    registry = _registry(repository)
    owner = process_snapshot().get(os.getpid())
    if owner is None or not owner.start_time:
        raise ValueError("cannot authenticate package scratch owner")
    path = Path(tempfile.mkdtemp(prefix="package-", dir=registry))
    info = path.lstat()
    marker = registry / (path.name + ".json")
    temporary = registry / ("." + marker.name)
    fd = os.open(temporary, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        record: dict[str, object] = {
            "version": 2,
            "name": path.name,
            "identity": [info.st_dev, info.st_ino],
            "owner": {"pid": owner.pid, "start_time": owner.start_time},
            "status": "prepared",
        }
        _write(fd, record)
        os.rename(temporary, marker)
        record["status"] = "active"
        _write(fd, record)
        return PackageScratch(path, fd, record)
    except BaseException:
        os.close(fd)
        raise

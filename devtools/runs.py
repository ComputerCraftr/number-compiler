"""Fresh, source-bound developer evidence with explicit completion status."""

from __future__ import annotations

import atexit
import contextlib
import fcntl
import io
import json
import os
import platform
import sys
import tempfile
import time
from collections.abc import Callable, Mapping
from datetime import UTC, datetime
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
from types import TracebackType
from typing import Literal, Self, TextIO
from uuid import uuid4

from devtools.checks.process_guard import GuardLockBusy, run_guarded
from devtools.checks.pyright_policy import node_executable, pyright_version
from devtools.paths import repository_root
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

EVIDENCE_SCHEMA_VERSION = 2


def utc_now() -> str:
    return datetime.now(UTC).isoformat()


def default_evidence_directory(root: Path) -> Path:
    """Choose a fresh evidence destination under the owning repository."""
    stamp = datetime.now(UTC).strftime("%Y%m%dT%H%M%SZ")
    return root / "results" / "runs" / f"{stamp}-{uuid4().hex}"


def _node_version(root: Path) -> str:
    """Record the Node version only when the private checker is installed."""
    if pyright_version(root) == "unavailable":
        return "unavailable"
    executable = node_executable()
    if executable is None:
        return "unavailable"
    try:
        with tempfile.TemporaryDirectory(
            prefix="number-compiler-node-version-"
        ) as directory:
            output = Path(directory) / "node-version.log"
            # A busy guard has not launched a child. Never retry a started probe.
            remaining = 5
            while True:
                try:
                    result = run_guarded(
                        (str(executable), "--version"), output=output, cwd=root
                    )
                    break
                except GuardLockBusy:
                    if not remaining:
                        raise
                    remaining -= 1
                    time.sleep(0.1)
            if result.outcome != "completed":
                return "unavailable"
            return output.read_text(encoding="utf-8").strip() or "unavailable"
    except (OSError, ValueError, RuntimeError):
        return "unavailable"


def _pylance_versions() -> str:
    """Read installed VS Code Pylance extension versions without launching it."""
    candidates = [
        Path.home() / ".vscode" / "extensions",
        Path.home() / ".vscode-insiders" / "extensions",
        Path.home() / ".vscode-server" / "extensions",
    ]
    configured = os.environ.get("VSCODE_EXTENSIONS_DIR")
    if configured:
        candidates.insert(0, Path(configured).expanduser())
    found: set[str] = set()
    for directory in candidates:
        try:
            manifests = directory.glob("ms-python.vscode-pylance-*/package.json")
            for manifest in manifests:
                try:
                    payload: object = json.loads(manifest.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError):
                    continue
                manifest_data = string_keyed_mapping(payload)
                value = (
                    manifest_data.get("version") if manifest_data is not None else None
                )
                if isinstance(value, str):
                    found.add(value)
        except OSError:
            continue
    return ",".join(sorted(found)) if found else "unavailable"


def tool_versions(root: Path | None = None) -> dict[str, str]:
    """Report selected Python and private editor/type-checker tool versions.

    Isabelle's version belongs to proof execution provenance. The release proof
    runner records the selected executable when a proof suite actually runs;
    creating an ordinary Python evidence run must not spawn it.
    """
    source_root = (root or repository_root()).resolve()
    result = {"python": platform.python_version()}
    for name in (
        "pip",
        "pytest",
        "pytest-timeout",
        "mypy",
        "ruff",
        "pyinstrument",
        "setuptools",
    ):
        try:
            result[name] = version(name)
        except PackageNotFoundError:
            result[name] = "unavailable"
    result["pyright"] = pyright_version(source_root)
    result["node"] = _node_version(source_root)
    result["pylance_extension"] = _pylance_versions()
    return result


def check_runner_versions(
    expected: Mapping[str, str], observed: Mapping[str, str]
) -> None:
    if expected != observed:
        changed = sorted(
            key
            for key in expected.keys() | observed.keys()
            if expected.get(key) != observed.get(key)
        )
        raise ValueError("runner tool versions changed: " + ", ".join(changed))


def promotion_guard(
    manifest: Mapping[str, object], step: str, command: tuple[str, ...]
) -> Mapping[str, object]:
    """Require one exact launch for a worker, proof export or wheel promotion."""
    from number_compiler.arithmetic.contracts.input_validation import is_object_list

    rows = manifest.get("steps")
    if not is_object_list(rows):
        raise ValueError("guard inventory is malformed")
    matches = [
        guard
        for row in rows
        if (guard := string_keyed_mapping(row)) is not None
        and guard.get("name") == step
    ]
    if len(matches) != 1 or matches[0].get("command") != list(command):
        raise ValueError("command does not match guarded execution")
    return matches[0]


class EvidenceRun:
    """One exclusive output directory; unfinished work never becomes a pass."""

    def __init__(
        self,
        *,
        root: Path | None = None,
        output_dir: Path | None = None,
        command: tuple[str, ...] | None = None,
        limits: Mapping[str, int | float] | None = None,
        evidence_mode: Literal["development", "acceptance"] = "development",
        durable_repository: Path | None = None,
    ) -> None:
        from devtools.checks.validation_policy import POLICY_VERSION
        from devtools.git_source import git_source
        from number_compiler.resources.temporal_diagnostics import (
            METRICS_SCHEMA_VERSION,
        )

        self.root = (root or repository_root()).resolve()
        if evidence_mode not in {"development", "acceptance"}:
            raise ValueError("evidence mode must be development or acceptance")
        self._git_before = git_source(self.root)
        if evidence_mode == "acceptance" and self._git_before.dirty:
            raise ValueError("acceptance evidence requires a clean committed tree")
        self.evidence_mode = evidence_mode
        self.path = output_dir or default_evidence_directory(self.root)
        self._durable = None
        if durable_repository is not None:
            from devtools.checks.durable_receipts import AnchoredRun

            self._durable = AnchoredRun(self.path, durable_repository)
            self.path = self._durable.root
        else:
            self.path = self.path.resolve()
            # mkdir itself is the atomic claim, including under timestamp collisions.
            self.path.mkdir(parents=True, exist_ok=False)
        self.closed = False
        self._entered = False
        self._steps: list[dict[str, object]] = []
        invocation = list(command or tuple(sys.orig_argv))
        if self._durable is not None:
            from hashlib import sha256

            invocation = [
                ("sha256:" + sha256(token.encode()).hexdigest())
                if any(prefix in token for prefix in ("/tmp/", "/var/folders/"))
                else token
                for token in invocation
            ]
        self.manifest: dict[str, object] = {
            "schema_version": EVIDENCE_SCHEMA_VERSION,
            "validation_policy_version": POLICY_VERSION,
            "execution_metrics_schema": METRICS_SCHEMA_VERSION,
            "command": invocation,
            "cwd": str(Path.cwd())
            if self._durable is None
            else "git:" + self._git_before.commit,
            "source_root": str(self.root),
            "tool_versions": tool_versions(self.root),
            "limits": dict(limits) if limits is not None else {"enforced": False},
            "git_source_before": self._git_before.as_dict(),
            "evidence_mode": evidence_mode,
            "durable_receipts": durable_repository is not None,
            "cacheable": False,
            "reusable": False,
            "acceptance_verified": False,
            "started_at": utc_now(),
            "outcome": "running",
            "steps": self._steps,
        }
        self._owner_fd: int | None = None
        if self._durable is None and self.path.parent == self.root / "results/runs":
            from devtools.checks.process_guard import process_snapshot

            pid = os.getpid()
            identity = process_snapshot()[pid]
            fd = os.open(self.path, os.O_DIRECTORY | os.O_RDONLY)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                self.manifest["run_owner"] = dict(
                    pid=pid,
                    start=identity.start_time,
                    run=self.path.name,
                    inode=os.fstat(fd).st_ino,
                )
                self._owner_fd = fd
            except BaseException:
                os.close(fd)
                raise
        try:
            self._write()
        except BaseException:
            self._release_owner()
            raise
        atexit.register(self._unfinished)

    def _release_owner(self) -> None:
        if self._owner_fd is not None:
            os.close(self._owner_fd)
            self._owner_fd = None

    def _write(self) -> None:
        payload = (json.dumps(self.manifest, indent=2) + "\n").encode()
        if self._durable is not None:
            self._durable.write("manifest.json", payload, replace=True)
        else:
            temporary = self.path / f".manifest-{uuid4().hex}.tmp"
            temporary.write_bytes(payload)
            os.replace(temporary, self.path / "manifest.json")

    def write_record(self, name: str, payload: bytes) -> None:
        """Publish a runner-authored record using the held run directory."""
        if self._durable is not None:
            self._durable.write(name, payload, replace=False)
        else:
            (self.path / name).write_bytes(payload)

    @property
    def durable(self) -> bool:
        return self._durable is not None

    def promote_scratch(
        self, name: str, path: Path, maximum: int, expected_sha256: str
    ) -> str:
        """Copy a validated stable scratch artifact through the held run FD."""
        if self._durable is None:
            raise ValueError("scratch promotion requires a durable run")
        from devtools.checks.durable_receipts import read_validated_scratch

        data, digest = read_validated_scratch(path, maximum)
        if digest != expected_sha256:
            raise ValueError("scratch artifact differs from validated digest")
        self._durable.write(name, data, replace=False)
        return digest

    def promote_tree(
        self, scratch: Path, artifacts: Mapping[str, str], guard: Mapping[str, object]
    ) -> dict[str, object]:
        """Promote a semantically checked inventory with its executed guard."""
        if self._durable is None:
            raise ValueError("tree promotion requires a durable run")
        from devtools.checks.artifact_promotion import (
            PromotionEvidence,
            promote_artifacts,
        )
        from number_compiler.arithmetic.contracts.input_validation import (
            is_object_list,
            string_keyed_mapping,
        )

        before = string_keyed_mapping(guard.get("git_source_before"))
        after = string_keyed_mapping(guard.get("git_source_after"))
        command = guard.get("command")
        if (
            before is None
            or after is None
            or not is_object_list(command)
            or any(type(x) is not str for x in command)
        ):
            raise ValueError("guard source or command is malformed")
        from devtools.git_source import git_source

        if (
            before != self.manifest.get("git_source_before")
            or git_source(self.root).as_dict() != before
        ):
            raise ValueError("promotion guard is not bound to the live run source")
        child_returncode = guard.get("child_returncode")
        if type(child_returncode) is not int:
            raise ValueError("guard return code is malformed")
        evidence = PromotionEvidence(
            tuple(x for x in command if isinstance(x, str)),
            before,
            after,
            str(guard.get("outcome")),
            child_returncode,
            guard.get("cleanup_confirmed") is True,
        )
        result = promote_artifacts(scratch, self._durable, artifacts, evidence)
        if git_source(self.root).as_dict() != before:
            raise ValueError("promotion source changed during publication")
        return result

    def ensure_durable_directory(self, relative: str) -> None:
        """Create a private descendant of the anchored durable run."""
        if self._durable is None:
            raise ValueError("directory requires a durable run")
        from devtools.checks.artifact_promotion import ensure_run_directory

        ensure_run_directory(self._durable, relative)

    def close_durable(self) -> None:
        if self._durable is not None:
            self._durable.close()
            self._durable = None

    def record(self, record: Mapping[str, object]) -> None:
        if self.closed:
            raise ValueError("cannot append to completed evidence")
        self._steps.append(dict(record))
        self._write()

    def finish(self, outcome: str) -> None:
        if self.closed:
            raise ValueError("evidence already completed")
        from devtools.checks.release_budget import retirement_clock
        from devtools.git_source import git_source

        with retirement_clock() if outcome != "completed" else contextlib.nullcontext():
            after = git_source(self.root)
        same_identity = (
            after.commit == self._git_before.commit
            and after.tree == self._git_before.tree
            and after.object_format == self._git_before.object_format
        )
        self.manifest.update(
            git_source_after=after.as_dict(),
            cacheable=False,
            reusable=False,
            git_identity_unchanged=same_identity,
            finished_at=utc_now(),
            outcome=outcome if same_identity else "git_identity_changed",
        )
        self._write()
        self.closed = True
        self._release_owner()
        atexit.unregister(self._unfinished)

    def mark_acceptance_complete(self) -> None:
        """Certify clean acceptance only after its checkout context succeeds."""
        if not self.closed:
            raise ValueError("acceptance evidence must finish before certification")
        if self.evidence_mode != "acceptance":
            raise ValueError("development evidence cannot certify acceptance")
        if self.manifest.get("outcome") != "completed":
            raise ValueError("only completed acceptance evidence can be certified")
        before = string_keyed_mapping(self.manifest.get("git_source_before"))
        after = string_keyed_mapping(self.manifest.get("git_source_after"))
        if before is None or after is None:
            raise ValueError("acceptance evidence is missing Git identities")
        keys = ("git_commit", "git_tree", "git_object_format")
        if (
            before.get("git_dirty") is not False
            or after.get("git_dirty") is not False
            or any(before.get(key) != after.get(key) for key in keys)
        ):
            raise ValueError("acceptance Git identity is not clean and unchanged")
        self.manifest.update(
            acceptance_verified=True,
            cacheable=True,
            reusable=True,
            acceptance_verified_at=utc_now(),
        )
        self._write()
        self.closed = True
        atexit.unregister(self._unfinished)

    def mark_acceptance_failed(self, detail: str) -> None:
        """Revoke reuse if detached-checkout verification or cleanup failed."""
        if not self.closed:
            raise ValueError("acceptance evidence must finish before invalidation")
        if self.evidence_mode != "acceptance":
            raise ValueError("development evidence has no acceptance claim")
        from devtools.git_source import git_source

        try:
            after = git_source(self.root).as_dict()
        except (OSError, RuntimeError) as error:
            after = None
            detail = f"{detail}; final Git inspection failed: {error}"
        self.manifest.update(
            git_source_after_acceptance_checkout=after,
            acceptance_verification_error=detail,
            acceptance_verified=False,
            cacheable=False,
            reusable=False,
            outcome="acceptance_verification_failed",
            finished_at=utc_now(),
        )
        self._write()

    def _unfinished(self) -> None:
        if not self.closed:
            self.finish("interrupted")

    def __enter__(self) -> Self:
        if self.closed or self._entered:
            raise ValueError("evidence context cannot be entered more than once")
        self._entered = True
        self._bytecode_before = sys.dont_write_bytecode
        sys.dont_write_bytecode = True
        return self

    def __exit__(
        self,
        kind: type[BaseException] | None,
        error: BaseException | None,
        traceback: TracebackType | None,
    ) -> None:
        try:
            if error is not None:
                self.manifest["error"] = {
                    "type": type(error).__name__,
                    "detail": str(error)[:1024],
                }
            if not self.closed:
                self.finish(
                    "completed"
                    if kind is None
                    else "interrupted"
                    if isinstance(error, (KeyboardInterrupt, SystemExit))
                    else "failed"
                )
        finally:
            sys.dont_write_bytecode = self._bytecode_before


_REPORT_RUNS: dict[tuple[Path, Path | None], EvidenceRun] = {}
_active_run: EvidenceRun | None = None


def report_run(root: Path | None = None) -> EvidenceRun:
    """Share one invocation's evidence across its JSON, CSV and Markdown outputs."""
    import argparse

    root = (root or repository_root()).resolve()
    if _active_run is not None and _active_run.root == root and not _active_run.closed:
        return _active_run
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--output-dir", type=Path)
    options, _ = parser.parse_known_args()
    root = (root or repository_root()).resolve()
    destination = options.output_dir.resolve() if options.output_dir else None
    key = (root, destination)
    run = _REPORT_RUNS.get(key)
    if run is None or run.closed:
        run = EvidenceRun(root=root, output_dir=destination)
        _REPORT_RUNS[key] = run
    return run


class _ReportStream(io.TextIOBase):
    """Tee a probe's existing stdout into its owned run, with bounded retention."""

    def __init__(self, original: TextIO, log: TextIO) -> None:
        self.original = original
        self.log = log
        self.remaining = 8 * 1024**2

    def write(self, text: str) -> int:
        size = len(text.encode("utf-8"))
        if size > self.remaining:
            raise ValueError("probe stdout exceeds the 8-MiB retained-log limit")
        self.remaining -= size
        self.log.write(text)
        return self.original.write(text)

    def flush(self) -> None:
        if not self.log.closed:
            self.log.flush()
        if not self.original.closed:
            self.original.flush()


def run_reported(main: Callable[[], int | None]) -> int:
    """Common --output-dir interface for existing probe entry points."""
    guarded = _guard_standalone_command()
    if guarded is not None:
        return guarded
    import argparse

    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--output-dir", type=Path)
    _, remaining = parser.parse_known_args()
    if "--worker" in remaining:
        result = main()
        return 0 if result is None else result
    global _active_run
    previous_run = _active_run
    run = report_run()
    _active_run = run
    original = sys.argv
    sys.argv = [sys.argv[0], *remaining]
    try:
        with run:
            stdout_path = run.path / "stdout.log"
            identity: tuple[int, int] | None = None
            size = 0
            try:
                with stdout_path.open("x") as log:
                    try:
                        with contextlib.redirect_stdout(_ReportStream(sys.stdout, log)):
                            result = main()
                    finally:
                        log.flush()
                        info = os.fstat(log.fileno())
                        identity = (info.st_dev, info.st_ino)
                        size = info.st_size
            finally:
                if identity is not None and size == 0:
                    from devtools.checks.guard_output import finalize_log

                    digest, omitted = finalize_log(
                        stdout_path, identity, size, complete=True
                    )
                    run.record(
                        {
                            "name": "reported-stdout",
                            "output_bytes": size,
                            "log_complete": True,
                            "log_omitted": omitted,
                            "log_sha256": digest,
                        }
                    )
            code = 0 if result is None else result
            run.finish("completed" if code == 0 else "failed")
            return code if run.manifest["outcome"] != "git_identity_changed" else 1
    finally:
        _active_run = previous_run
        sys.argv = original


def _guard_standalone_command() -> int | None:
    """Re-exec a direct developer command through the shared process guard."""
    if _trusted_guard_context():
        return None
    from devtools.checks.process_guard import run_guarded
    from devtools.checks.test_run_evidence import PROVENANCE_MODE_ENV
    from devtools.checks.validation_policy import PYTHON_COMMAND

    original_arguments = tuple(sys.orig_argv[1:])
    if not original_arguments:
        raise RuntimeError("cannot recover argv for guarded developer command")
    command = (sys.executable, *original_arguments)
    from devtools.git_source import git_source

    cwd = Path.cwd().resolve()
    source_before = git_source(cwd)
    root = repository_root()
    requested = None
    for index, argument in enumerate(command):
        if argument == "--output-dir" and index + 1 < len(command):
            requested = Path(command[index + 1]).resolve()
            break
    run_path = default_evidence_directory(root)
    run_path.mkdir(parents=True, exist_ok=False)
    probe_output = run_path / "probe"
    child_command = command
    is_worker = "--worker" in command
    if not is_worker and requested is None:
        child_command = (*command, "--output-dir", str(probe_output))
    guard_output = run_path / "guard.log"
    try:
        child_environment = dict(os.environ)
        child_environment[PROVENANCE_MODE_ENV] = "development"
        child_environment.pop("NUMBER_COMPILER_ACCEPTANCE_ROOT", None)
        source_path = str((root / "src").resolve())
        existing_path = child_environment.get("PYTHONPATH")
        child_environment["PYTHONPATH"] = (
            source_path
            if not existing_path
            else os.pathsep.join((source_path, existing_path))
        )
        result = run_guarded(
            tuple(child_command),
            cwd=cwd,
            output=guard_output,
            timeout=PYTHON_COMMAND.timeout_seconds,
            memory_bytes=PYTHON_COMMAND.memory_bytes,
            environment=child_environment,
        )
    except (OSError, RuntimeError, ValueError) as error:
        payload = {
            "schema_version": EVIDENCE_SCHEMA_VERSION,
            "outcome": "incomplete",
            "detail": str(error),
            "git_source_before": source_before.as_dict(),
            "evidence_mode": "development",
            "cacheable": False,
            "reusable": False,
        }
        (run_path / "guard.json").write_text(json.dumps(payload, indent=2) + "\n")
        print(f"guarded command incomplete: {error}", file=sys.stderr)
        return 1
    from devtools.checks.guard_output import read_guard_text

    content = read_guard_text(guard_output, result)
    if content:
        sys.stdout.write(content)
        sys.stdout.flush()
    source_after = git_source(cwd)
    outcome = result.outcome
    payload = {
        "schema_version": EVIDENCE_SCHEMA_VERSION,
        "outcome": outcome,
        "detail": result.detail,
        "child_returncode": result.child_returncode,
        "elapsed_seconds": result.elapsed_seconds,
        "sampled_peak_bytes": result.sampled_peak_bytes,
        "memory_limit_bytes": result.memory_limit_bytes,
        "memory_measurement": result.memory_measurement,
        "cleanup_confirmed": result.cleanup_confirmed,
        "git_source_before": source_before.as_dict(),
        "git_source_after": source_after.as_dict(),
        "evidence_mode": "development",
        "cacheable": False,
        "reusable": False,
    }
    (run_path / "guard.json").write_text(json.dumps(payload, indent=2) + "\n")
    nested_manifest = probe_output / "manifest.json"
    if outcome != "completed" and nested_manifest.is_file():
        try:
            nested = string_keyed_mapping(
                json.loads(nested_manifest.read_text(encoding="utf-8"))
            )
        except (OSError, json.JSONDecodeError):
            nested = None
        if nested is not None and nested.get("outcome") == "running":
            updated = dict(nested)
            updated.update(
                outcome="incomplete",
                cacheable=False,
                reusable=False,
                guarded_command_outcome=outcome,
                guarded_command_detail=result.detail,
                finished_at=utc_now(),
            )
            nested_manifest.write_text(json.dumps(updated, indent=2) + "\n")
    if outcome != "completed":
        print(
            f"guarded command {outcome}: {result.detail}; evidence: {run_path}",
            file=sys.stderr,
        )
        return 1
    return result.child_returncode


def _trusted_guard_context() -> bool:
    """Reuse a live lease only when it already enforces Python command limits."""
    from devtools.checks.process_guard import (
        DEADLINE_ENV,
        MEMORY_BUDGET_ENV,
        guard_context_is_live,
    )
    from devtools.checks.validation_policy import (
        PYTHON_COMMAND_SECONDS,
        PYTHON_MEMORY_BYTES,
    )

    if not guard_context_is_live(os.environ):
        return False
    try:
        remaining = float(os.environ[DEADLINE_ENV]) - time.monotonic()
        memory_bytes = int(os.environ[MEMORY_BUDGET_ENV])
    except (KeyError, ValueError):
        return False
    return (
        0 < remaining <= PYTHON_COMMAND_SECONDS and memory_bytes <= PYTHON_MEMORY_BYTES
    )

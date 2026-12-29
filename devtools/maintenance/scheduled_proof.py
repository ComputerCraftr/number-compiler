"""Submit one source-pinned Isabelle turn to the shared host profile."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import selectors
import signal
import subprocess
import sys
import time
from pathlib import Path

from devtools.checks.guard_output import python_argv, python_env
from devtools.checks.process_guard import MEMORY_BUDGET_ENV
from devtools.checks.proof_turn import Job, run_turn, settings_digest
from devtools.checks.validation_policy import ISABELLE_MEMORY_BYTES, ISABELLE_THREADS

_DISPATCH_SLACK_SECONDS = 30
_CANCEL_GRACE_SECONDS = 15


def _effective_memory() -> int:
    """Match the nested process guard's inherited positive memory cap."""
    inherited = os.environ.get(MEMORY_BUDGET_ENV)
    if inherited is None:
        return ISABELLE_MEMORY_BYTES
    try:
        memory = int(inherited)
    except ValueError as error:
        raise ValueError("inherited memory budget is invalid") from error
    if memory <= 0:
        raise ValueError("inherited memory budget must be positive")
    return min(memory, ISABELLE_MEMORY_BYTES)


def _bound_settings(job: Job, memory: int) -> str:
    """Include the enforced reservation in the queue's toolchain identity."""
    value = f"{settings_digest(job)}\0{memory}".encode()
    return hashlib.sha256(value).hexdigest()


def check_supervisor_settings(
    job: Job, settings: str | None, memory: int | None
) -> None:
    if memory is None or memory != _effective_memory():
        raise ValueError("queued proof memory budget changed")
    if _bound_settings(job, memory) != settings:
        raise ValueError("queued proof settings changed")


def proof_request(
    job: Job,
    *,
    profile: Path,
    logs: Path,
    disk_bytes: int,
    wait_seconds: int,
    slot: int,
    resume_token: str | None = None,
) -> dict[str, object]:
    """Bind ticket identity to source and requested work, excluding scratch."""
    job.check()
    if job.cwd != Path.cwd() or job.release or job.landing_slice:
        raise ValueError("expected a selected local proof turn")
    if not 480 <= slot <= 1200 or disk_bytes <= 0:
        raise ValueError("invalid proof reservation")
    if not logs.is_absolute() or logs.exists() or logs.is_symlink():
        raise ValueError("require a new absolute receipt path")
    if not job.roots or len(set(job.roots)) != len(job.roots):
        raise ValueError("require distinct session names")
    features = sorted(job.roots)
    canonical = Job(job.cwd, job.revision, job.executable, job.cache, tuple(features))
    memory = _effective_memory()
    digest = _bound_settings(canonical, memory)
    request: dict[str, object] = {
        "schema": "dispatch-profile-job-v1",
        "profile": str(profile),
        "source": job.revision,
        "scope": "number-compiler:isabelle:proof-turn",
        "features": features,
        "toolchain": digest,
        "request": {
            "cpu_units": ISABELLE_THREADS,
            "memory_bytes": memory,
            "disk_bytes": disk_bytes,
            "resources": [
                f"cache:{job.cache.resolve(strict=True)}",
                f"target:{job.cwd}",
                f"target:{logs.resolve(strict=False)}",
            ],
            "wait_seconds": wait_seconds,
            "timeout_seconds": slot + 60,
        },
        "command": python_argv(
            "source",
            "-m",
            "devtools.maintenance.scheduled_proof",
            "--supervisor",
            str(os.getpid()),
            "--revision",
            job.revision,
            "--settings",
            digest,
            "--memory-bytes",
            str(memory),
            "--isabelle",
            str(job.executable),
            "--cache",
            str(job.cache),
            "--logs",
            str(logs),
            "--slot",
            str(slot),
            *features,
        ),
    }
    if resume_token is not None:
        if len(resume_token) != 64 or any(
            c not in "0123456789abcdef" for c in resume_token
        ):
            raise ValueError("invalid scheduler resume token")
        request["resume_token"] = resume_token
    return request


def dispatch_turn(request: dict[str, object]) -> tuple[dict[str, object], int]:
    """Run the configured standalone scheduler and validate its bounded receipt."""
    executable = os.environ.get("DISPATCH_CORE_PYTHON", "")
    if not executable or not Path(executable).is_absolute():
        raise ValueError("DISPATCH_CORE_PYTHON must be an absolute executable path")
    argv = python_argv(
        "isolated", "-m", "dispatch_core.host_lease.scheduler", executable=executable
    )
    command = request.get("command")
    claim = request.get("request")
    if not isinstance(command, list) or command.count("--supervisor") != 1:
        raise ValueError("invalid proof command")
    if not isinstance(claim, dict):
        raise TypeError("invalid scheduler claim")
    wait = claim.get("wait_seconds")
    timeout = claim.get("timeout_seconds")
    if (
        type(wait) is not int
        or not 0 < wait <= 3600
        or type(timeout) is not int
        or not 0 < timeout <= 86400
    ):
        raise ValueError("invalid scheduler duration")
    supervisor_index = command.index("--supervisor") + 1
    if supervisor_index >= len(command):
        raise ValueError("invalid proof supervisor")
    command = command.copy()
    body = dict(request)
    body["command"] = command
    # Check the size before starting a process; PID replacement adds at most 20 bytes.
    if len(json.dumps(body).encode()) + 20 > 1024 * 1024:
        raise ValueError("scheduler request too large")
    child = subprocess.Popen(
        argv,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        start_new_session=True,
        env=python_env(),
    )
    previous = {}
    cancellation: float | None = None
    failure: str | None = None

    def cancel(number: int, reason: str) -> None:
        nonlocal cancellation, failure
        if cancellation is None:
            cancellation = time.monotonic() + _CANCEL_GRACE_SECONDS
            failure = reason
            try:
                os.kill(child.pid, number)
            except ProcessLookupError:
                pass

    def forward(number: int, _frame: object) -> None:
        cancel(number, "scheduler interrupted without a confirmed receipt")

    data = bytearray()
    try:
        for number in (signal.SIGINT, signal.SIGTERM):
            previous[number] = signal.signal(number, forward)
        command[supervisor_index] = str(child.pid)
        payload = json.dumps(body, separators=(",", ":")).encode()
        assert child.stdin is not None and child.stdout is not None
        os.set_blocking(child.stdin.fileno(), False)
        os.set_blocking(child.stdout.fileno(), False)
        deadline = time.monotonic() + wait + timeout + _DISPATCH_SLACK_SECONDS
        sent = 0
        with selectors.DefaultSelector() as selector:
            selector.register(child.stdin, selectors.EVENT_WRITE)
            selector.register(child.stdout, selectors.EVENT_READ)
            while selector.get_map():
                now = time.monotonic()
                if cancellation is None and now >= deadline:
                    cancel(
                        signal.SIGTERM,
                        "scheduler deadline expired without a confirmed receipt",
                    )
                if cancellation is not None and now >= cancellation:
                    raise TimeoutError(
                        f"{failure}; scheduler ownership remains unresolved"
                    )
                for key, _ in selector.select(0.1):
                    if key.fileobj is child.stdin:
                        try:
                            sent += os.write(child.stdin.fileno(), payload[sent:])
                        except BrokenPipeError:
                            sent = len(payload)
                        if sent == len(payload):
                            selector.unregister(child.stdin)
                            child.stdin.close()
                    else:
                        chunk = os.read(child.stdout.fileno(), 65537 - len(data))
                        if not chunk:
                            selector.unregister(child.stdout)
                        else:
                            data.extend(chunk)
                            if len(data) > 65536:
                                cancel(signal.SIGTERM, "scheduler receipt too large")
                                selector.unregister(child.stdout)
            # EOF does not prove the scheduler itself has exited.
            while child.poll() is None:
                now = time.monotonic()
                if cancellation is None and now >= deadline:
                    cancel(
                        signal.SIGTERM,
                        "scheduler deadline expired without a confirmed receipt",
                    )
                if cancellation is not None and now >= cancellation:
                    raise TimeoutError(
                        f"{failure}; scheduler ownership remains unresolved"
                    )
                time.sleep(0.05)
        code = child.wait()
        if failure == "scheduler receipt too large":
            raise ValueError(failure)
    finally:
        if child.poll() is None and cancellation is None:
            cancel(signal.SIGTERM, "scheduler exchange failed")
            try:
                child.wait(timeout=_CANCEL_GRACE_SECONDS)
            except subprocess.TimeoutExpired:
                pass
        if child.stdin is not None:
            child.stdin.close()
        if child.stdout is not None:
            child.stdout.close()
        for number, handler in previous.items():
            signal.signal(number, handler)

    def unique(pairs: list[tuple[str, object]]) -> dict[str, object]:
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate scheduler receipt field")
        return result

    result = json.loads(data, object_pairs_hook=unique)
    if (
        not isinstance(result, dict)
        or result.get("schema") != "dispatch-scheduler-receipt-v1"
    ):
        raise ValueError("invalid scheduler receipt")
    status = result.get("status")
    exit_code = result.get("exit_code")
    if failure is not None and status == "passed":
        raise ValueError("scheduler passed after cancellation")
    if status != "error" or "job_id" in result:
        job_id = result.get("job_id")
        generation = result.get("generation")
        scratch = result.get("scratch")
        if (
            not isinstance(job_id, str)
            or len(job_id) != 32
            or any(c not in "0123456789abcdef" for c in job_id)
            or not isinstance(generation, str)
            or len(generation) != 32
            or any(c not in "0123456789abcdef" for c in generation)
            or not isinstance(scratch, str)
            or (scratch != "" and not Path(scratch).is_absolute())
        ):
            raise ValueError("invalid scheduler receipt identity")
    if status == "requeue":
        token = result.get("resume_token")
        expiry = result.get("expires_monotonic")
        if (
            not isinstance(token, str)
            or len(token) != 64
            or any(c not in "0123456789abcdef" for c in token)
            or isinstance(expiry, bool)
            or not isinstance(expiry, (int, float))
            or not 0 < expiry < float("inf")
        ):
            raise ValueError("invalid scheduler requeue receipt")
    if status == "passed" and code == 0 and type(exit_code) is int and exit_code == 0:
        return result, 0
    if status in {"requeue", "duplicate"} and code == 1 and exit_code is None:
        return result, 75
    if (
        status in {"failed", "interrupted"}
        and type(exit_code) is int
        and 0 < exit_code < 256
        and code == exit_code
    ):
        return result, 1
    if (
        status in {"error", "timeout", "unverified", "abandoned"}
        and code == 1
        and exit_code is None
    ):
        return result, 1
    raise ValueError("scheduler receipt and exit status disagree")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--isabelle", required=True, type=Path)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--logs", required=True, type=Path)
    parser.add_argument("--slot", default=480, type=int)
    parser.add_argument("--supervisor", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--settings", help=argparse.SUPPRESS)
    parser.add_argument("--memory-bytes", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--profile", type=Path)
    parser.add_argument("--disk-bytes", type=int)
    parser.add_argument("--wait-seconds", default=120, type=int)
    parser.add_argument("--resume-stdin", action="store_true")
    parser.add_argument("roots", nargs="+")
    options = parser.parse_args()
    job = Job(
        Path.cwd(),
        options.revision,
        options.isabelle,
        options.cache,
        tuple(options.roots),
    )
    if options.supervisor is not None:
        if options.supervisor != os.getppid() or os.getsid(0) != os.getpid():
            parser.error("expected a new session under the submitting scheduler")
        job.check()
        check_supervisor_settings(job, options.settings, options.memory_bytes)
        # The host scheduler owns admission. Keep cache quarantine local and
        # distinct from the release runner's inner cache lock.
        turn = run_turn(
            job, job.cache / "proof-turn.lock", options.logs, slot=options.slot
        )
        print(turn, file=sys.stderr)
        return 0
    if options.profile is None or options.disk_bytes is None:
        parser.error("a shared host profile and disk reservation are required")
    request = proof_request(
        job,
        profile=options.profile,
        logs=options.logs,
        slot=options.slot,
        disk_bytes=options.disk_bytes,
        wait_seconds=options.wait_seconds,
        resume_token=sys.stdin.readline(66).strip() if options.resume_stdin else None,
    )
    result, status = dispatch_turn(request)
    print(json.dumps(result))
    return status


if __name__ == "__main__":
    raise SystemExit(main())

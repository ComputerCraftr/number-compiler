"""Guarded child startup and explicit silent-output evidence."""

import hashlib
import os
import signal
import sys
from collections.abc import Mapping
from pathlib import Path

import pytest

from devtools.checks import installed_environment, process_guard, release_workers
from devtools.checks.package_release import reproducible_wheel_environment
from devtools.checks.test_run_evidence import pytest_environment
from tests.support.durable_receipts_fixture import (
    injected_durable_store as injected_durable_store,
)

PROBE = str(
    Path(__file__).resolve().parents[1] / "support/subprocess_probes/producer_child.py"
)


def _assert_confirmed_empty(row: Mapping[object, object]) -> None:
    assert row["cleanup_confirmed"] is True and row["log_complete"] is True
    assert row["log_omitted"] is True and row["output_bytes"] == 0
    assert row["log_sha256"] == hashlib.sha256(b"").hexdigest()


@pytest.mark.parametrize(
    ("statement", "returncode", "outcome"),
    (
        ("0", 0, "completed"),
        ("7", 7, "child_failed"),
        (
            "signal",
            -signal.SIGTERM,
            "child_failed",
        ),
    ),
)
def test_guard_omits_only_confirmed_empty_streams(
    tmp_path: Path, statement: str, returncode: int, outcome: str
) -> None:
    output = tmp_path / "guard.log"
    result = process_guard.run_guarded(
        (sys.executable, PROBE, statement), output=output, lock_path=tmp_path / "lock"
    )
    assert result.child_returncode == returncode and result.outcome == outcome
    assert result.cleanup_confirmed and result.log_complete and result.log_omitted
    assert result.output_bytes == 0
    assert result.log_sha256 == hashlib.sha256(b"").hexdigest()
    assert not output.exists()


def test_guard_suppresses_bytecode_in_explicit_child_environment(
    tmp_path: Path,
) -> None:
    (tmp_path / "guarded_import.py").write_text("answer = 42\n")
    output = tmp_path / "guard.log"
    result = process_guard.run_guarded(
        (
            sys.executable,
            PROBE,
            "environment",
            "guarded_import",
        ),
        cwd=tmp_path,
        output=output,
        lock_path=tmp_path / "lock",
        environment={
            **os.environ,
            "PYTHONPATH": str(tmp_path),
            "PYTHONDONTWRITEBYTECODE": "0",
            "PIP_NO_COMPILE": "1",
        },
    )
    assert result.outcome == "completed"
    assert output.read_text().strip() == "True None"
    assert not (tmp_path / "__pycache__").exists()


def test_sanitized_and_wheel_environments_force_no_bytecode(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("PYTHONDONTWRITEBYTECODE", "0")
    monkeypatch.setenv("PIP_NO_COMPILE", "1")
    environments = (
        installed_environment.installed_environment(
            {"PYTHONPATH": "bad", "PYTHONDONTWRITEBYTECODE": "0"}
        ),
        pytest_environment(),
        reproducible_wheel_environment(
            {}, {"PYTHONDONTWRITEBYTECODE": "0"}, platform="linux"
        ),
    )
    for environment in environments:
        assert environment["PYTHONDONTWRITEBYTECODE"] == "1"
        assert "PIP_NO_COMPILE" not in environment
    assert "PYTHONPATH" not in environments[0]


def _live(_env: object) -> bool:
    return True


def _one(_count: object) -> int:
    return 1


def test_worker_pool_records_empty_success_failure_and_signal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(release_workers, "guard_context_is_live", _live)
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    statements = (
        "0",
        "7",
        "signal",
    )
    jobs = tuple(
        release_workers.Job(
            tmp_path / f"job-{index}",
            (sys.executable, PROBE, statement),
            {**os.environ, "PYTHONDONTWRITEBYTECODE": "0"},
        )
        for index, statement in enumerate(statements)
    )
    rows = release_workers.WorkerPool(scratch).run(jobs, 2)
    assert [row.returncode for row in rows] == [0, 7, -signal.SIGTERM]
    for job, row in zip(jobs, rows, strict=True):
        assert row.log_complete and row.log_omitted and row.output_bytes == 0
        assert row.log_sha256 == hashlib.sha256(b"").hexdigest()
        assert not (job.directory / "stdout.log").exists()


def test_disposable_pip_install_and_isolated_import_leave_no_bytecode(
    tmp_path: Path,
) -> None:
    import subprocess

    from tests.repository.test_installed_contents import fixture_wheel_bytes

    wheel = tmp_path / "no_bytecode_probe-1.0-py3-none-any.whl"
    metadata = "no_bytecode_probe-1.0.dist-info"
    wheel.write_bytes(
        fixture_wheel_bytes(
            {
                "no_bytecode_probe.py": b"answer = 42\n",
                f"{metadata}/METADATA": b"Metadata-Version: 2.1\nName: no-bytecode-probe\nVersion: 1.0\n",
                f"{metadata}/WHEEL": b"Wheel-Version: 1.0\nGenerator: test\nRoot-Is-Purelib: true\nTag: py3-none-any\n",
                f"{metadata}/RECORD": b"",
            }
        )
    )
    environment = installed_environment.installed_environment(
        {**os.environ, "PIP_NO_COMPILE": "1"}
    )
    assert "PIP_NO_COMPILE" not in environment
    environment["PIP_DISABLE_PIP_VERSION_CHECK"] = "1"
    venv = tmp_path / "environment"
    subprocess.run(
        [sys.executable, "-B", "-m", "venv", "--without-pip", str(venv)],
        env=environment,
        check=True,
        capture_output=True,
    )
    assert not tuple(venv.rglob("*.pyc"))
    assert not tuple(venv.rglob("__pycache__"))
    python = venv / "bin/python"
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "pip",
            "--python",
            str(python),
            "install",
            "--no-compile",
            "--no-deps",
            "--no-index",
            str(wheel),
        ],
        env=environment,
        check=True,
        capture_output=True,
    )
    assert not tuple(venv.rglob("*.pyc"))
    assert not tuple(venv.rglob("__pycache__"))
    subprocess.run(
        [
            str(python),
            "-I",
            "-B",
            PROBE,
            "installed",
        ],
        env=environment,
        check=True,
        capture_output=True,
    )
    assert not tuple(venv.rglob("*.pyc"))
    assert not tuple(venv.rglob("__pycache__"))

    from devtools.benchmarks.cli_startup import install_wheel

    benchmark_venv = tmp_path / "benchmark-environment"
    install_wheel(wheel, benchmark_venv, environment)
    assert not tuple(benchmark_venv.rglob("*.pyc"))
    assert not tuple(benchmark_venv.rglob("__pycache__"))


@pytest.mark.parametrize("outcome", ("success", "failure", "signal"))
def test_reported_empty_stdout_is_recorded_after_close(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, outcome: str
) -> None:
    from devtools import runs

    class Run:
        path = tmp_path
        manifest: dict[str, object] = {"outcome": "running"}
        records: list[dict[str, object]] = []

        def __enter__(self) -> "Run":
            return self

        def __exit__(self, _kind: object, error: object, _traceback: object) -> None:
            if error is not None:
                self.manifest["outcome"] = "interrupted"

        def record(self, record: dict[str, object]) -> None:
            self.records.append(record)

        def finish(self, result: str) -> None:
            self.manifest["outcome"] = result

    run = Run()
    monkeypatch.setattr(runs, "_guard_standalone_command", lambda: None)
    monkeypatch.setattr(runs, "report_run", lambda: run)
    monkeypatch.setattr(sys, "argv", ["probe"])

    def main() -> int:
        if outcome == "signal":
            raise KeyboardInterrupt("interrupted")
        return 0 if outcome == "success" else 7

    if outcome == "signal":
        with pytest.raises(KeyboardInterrupt):
            runs.run_reported(main)
    else:
        assert runs.run_reported(main) == (0 if outcome == "success" else 7)
    assert run.records == [
        {
            "name": "reported-stdout",
            "output_bytes": 0,
            "log_complete": True,
            "log_omitted": True,
            "log_sha256": hashlib.sha256(b"").hexdigest(),
        }
    ]
    assert not (tmp_path / "stdout.log").exists()


def test_real_native_quality_producer_publishes_empty_worker_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import json
    from types import SimpleNamespace

    from devtools.checks import native_reverse_quality

    report = tmp_path / "report"
    report.mkdir()
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    monkeypatch.setattr(
        native_reverse_quality, "report_run", lambda: SimpleNamespace(path=report)
    )
    monkeypatch.setattr(release_workers, "guard_context_is_live", _live)
    monkeypatch.setattr(release_workers, "worker_limit", _one)
    assert native_reverse_quality.execute_quality_commands(
        [("unit-0000", (sys.executable, PROBE, "0"))], scratch
    )
    directory = report / "native-quality-workers"
    records = json.loads((directory / "outcomes.json").read_text())
    assert records[0]["returncode"] == 0
    assert records[0]["output_bytes"] == 0
    assert records[0]["log_complete"] is True and records[0]["log_omitted"] is True
    assert records[0]["log_sha256"] == hashlib.sha256(b"").hexdigest()
    assert not (directory / "unit-0000/stdout.log").exists()


def test_guard_cli_publishes_omitted_empty_log_receipt(tmp_path: Path) -> None:
    import json
    import subprocess
    import time
    from uuid import uuid4

    output = tmp_path / "child.log"
    report = tmp_path / "guard.json"
    environment = {
        **os.environ,
        process_guard.GUARDED_COMMAND_ENV: uuid4().hex,
        process_guard.GUARDED_PARENT_PID_ENV: str(os.getpid()),
        process_guard.DEADLINE_ENV: str(time.monotonic() + 30),
        process_guard.MEMORY_BUDGET_ENV: str(4 * 1024**3),
    }
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "devtools.checks.process_guard",
            "--output",
            str(output),
            "--report",
            str(report),
            "--",
            sys.executable,
            PROBE,
            "0",
        ],
        env=environment,
        check=True,
        capture_output=True,
        timeout=15,
    )
    result = json.loads(report.read_text())
    assert result["outcome"] == "completed" and result["cleanup_confirmed"] is True
    assert result["output_bytes"] == 0 and result["log_complete"] is True
    assert result["log_omitted"] is True
    assert result["log_sha256"] == hashlib.sha256(b"").hexdigest()
    assert not output.exists()


@pytest.mark.parametrize("status", (0, 7, -signal.SIGTERM))
def test_release_records_empty_guard_in_durable_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, status: int
) -> None:
    from collections.abc import Callable
    from typing import cast

    from devtools.checks import release
    from devtools.checks.durable_receipts import ensure_private_run_store
    from devtools.runs import EvidenceRun
    from number_compiler.arithmetic.contracts.input_validation import (
        is_object_list,
        object_mapping,
    )
    from tests.support.git_repositories import commit_fixture

    repo = tmp_path / "repo"
    repo.mkdir()
    (repo / "source.py").write_text("value = 1\n")
    commit_fixture(repo)
    store = ensure_private_run_store(repo)
    output = store / "empty-guard"
    real_guard = cast(
        Callable[..., process_guard.GuardResult], process_guard.run_guarded
    )

    def isolated_guard(*args: object, **kwargs: object) -> process_guard.GuardResult:
        return real_guard(*args, lock_path=tmp_path / "guard.lock", **kwargs)

    monkeypatch.setattr(release, "run_guarded", isolated_guard)
    statement = "signal" if status < 0 else str(status)
    with EvidenceRun(
        root=repo,
        output_dir=output,
        evidence_mode="acceptance",
        durable_repository=repo,
    ) as run:
        passed = release.execute(
            run, "silent", (sys.executable, PROBE, statement), acceptance=True
        )
        assert passed is (status == 0)
        steps = run.manifest["steps"]
        assert is_object_list(steps)
        row = object_mapping(steps[-1])
        assert row is not None
        assert row["child_returncode"] == status
        _assert_confirmed_empty(row)
        assert row["scratch_log"] is None
        assert row["promoted_log_sha256"] == (
            hashlib.sha256(b"").hexdigest() if status == 0 else None
        )
        assert not (run.path / "silent.log").exists()
        run.finish("completed" if passed else "failed")
    run.close_durable()


def test_native_worker_environment_blocks_bytecode_before_start(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(release_workers, "guard_context_is_live", _live)
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    (tmp_path / "pool_import.py").write_text("value = 1\n")
    job = release_workers.Job(
        tmp_path / "worker",
        (
            sys.executable,
            PROBE,
            "environment",
            "pool_import",
        ),
        {
            **os.environ,
            "PYTHONPATH": str(tmp_path),
            "PYTHONDONTWRITEBYTECODE": "0",
            "PIP_NO_COMPILE": "1",
        },
    )
    row = release_workers.WorkerPool(scratch).run((job,), 1)[0]
    log = job.directory / "stdout.log"
    assert row.returncode == 0 and row.log_complete and not row.log_omitted
    assert log.read_text().strip() == "True None"
    assert row.output_bytes == log.stat().st_size
    assert row.log_sha256 == hashlib.sha256(log.read_bytes()).hexdigest()
    assert not (tmp_path / "__pycache__").exists()


def test_empty_guard_receipt_rejects_missing_or_changed_stream(tmp_path: Path) -> None:
    from dataclasses import replace

    from devtools.checks.guard_output import read_guard_text

    output = tmp_path / "guard.log"
    result = process_guard.run_guarded(
        (sys.executable, PROBE, "0"), output=output, lock_path=tmp_path / "lock"
    )
    assert read_guard_text(output, result) == ""
    with pytest.raises(FileNotFoundError):
        read_guard_text(output, replace(result, log_omitted=False))
    output.write_text("changed")
    with pytest.raises(ValueError, match="invalid empty"):
        read_guard_text(output, result)
    output.unlink()
    with pytest.raises(ValueError, match="invalid empty"):
        read_guard_text(output, replace(result, log_sha256="0" * 64))


@pytest.mark.parametrize("bad", (None, "missing", "digest", "incomplete"))
def test_quality_join_rejects_missing_worker_stream_evidence(
    tmp_path: Path, bad: str | None
) -> None:
    import json
    from types import SimpleNamespace
    from typing import cast

    from devtools.checks.quality_workers import run_quality_workers
    from devtools.runs import EvidenceRun

    root = tmp_path / "checkout"
    root.mkdir()
    output = tmp_path / "output"
    output.mkdir()
    records: list[dict[str, object]] = []
    run = SimpleNamespace(path=output, root=root, record=records.append)

    def execute(_run: object, _name: str, _command: object, **_options: object) -> bool:
        worker = output / "quality-workers"
        (worker / "ruff").mkdir(parents=True)
        row: dict[str, object] = {
            "name": "ruff",
            "returncode": 0,
            "output_bytes": 0,
            "log_complete": True,
            "log_omitted": True,
            "log_sha256": hashlib.sha256(b"").hexdigest(),
        }
        if bad == "missing":
            del row["log_complete"]
        elif bad == "digest":
            row["log_sha256"] = "0" * 64
        elif bad == "incomplete":
            row["log_complete"] = False
        (worker / "outcomes.json").write_text(json.dumps([row]))
        return True

    passed = run_quality_workers(
        cast(EvidenceRun, run),
        (("ruff", ("ruff", "check")),),
        1,
        execute,
        acceptance=True,
    )
    assert passed is (bad is None)
    assert records[-1]["outcome"] == ("validated" if bad is None else "rejected")


def test_worker_artifact_inventory_retains_nonempty_logs_and_checks_collection(
    tmp_path: Path,
) -> None:
    import json

    from devtools.checks.guard_output import worker_log_artifacts

    for name in ("collection", "worker-1"):
        (tmp_path / name).mkdir()
    data = b"reported output\n"
    (tmp_path / "worker-1/stdout.log").write_bytes(data)
    worker = {
        "name": "worker-1",
        "output_bytes": len(data),
        "log_complete": True,
        "log_omitted": False,
        "log_sha256": hashlib.sha256(data).hexdigest(),
    }
    collection = {
        "name": "collection",
        "output_bytes": 0,
        "log_complete": True,
        "log_omitted": True,
        "log_sha256": hashlib.sha256(b"").hexdigest(),
    }
    (tmp_path / "outcomes.json").write_text(json.dumps([worker]))
    (tmp_path / "collection-outcome.json").write_text(json.dumps(collection))
    assert worker_log_artifacts(tmp_path, collection=True) == (
        tmp_path / "collection-outcome.json",
        tmp_path / "worker-1/stdout.log",
    )
    collection["log_complete"] = False
    (tmp_path / "collection-outcome.json").write_text(json.dumps(collection))
    with pytest.raises(ValueError, match="malformed"):
        worker_log_artifacts(tmp_path, collection=True)


def test_guard_cli_sigterm_finalizes_only_after_silent_child_retirement(
    tmp_path: Path,
) -> None:
    import json
    import subprocess
    import time
    from uuid import uuid4

    output = tmp_path / "child.log"
    report = tmp_path / "guard.json"
    ready = tmp_path / "ready"
    environment = {
        **os.environ,
        process_guard.GUARDED_COMMAND_ENV: uuid4().hex,
        process_guard.GUARDED_PARENT_PID_ENV: str(os.getpid()),
        process_guard.DEADLINE_ENV: str(time.monotonic() + 30),
        process_guard.MEMORY_BUDGET_ENV: str(4 * 1024**3),
    }
    guard = subprocess.Popen(
        [
            sys.executable,
            "-B",
            "-m",
            "devtools.checks.process_guard",
            "--output",
            str(output),
            "--report",
            str(report),
            "--",
            sys.executable,
            PROBE,
            "wait",
            str(ready),
        ],
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        deadline = time.monotonic() + 8
        while (
            not ready.exists() and guard.poll() is None and time.monotonic() < deadline
        ):
            time.sleep(0.02)
        assert ready.exists()
        guard.terminate()
        _out, _err = guard.communicate(timeout=10)
        assert guard.returncode == 1
        result = json.loads(report.read_text())
        assert result["outcome"] == "interrupted"
        _assert_confirmed_empty(result)
        assert not output.exists()
    finally:
        if guard.poll() is None:
            guard.kill()
            guard.communicate(timeout=10)

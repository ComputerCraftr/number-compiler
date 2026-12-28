"""Mandatory quality failures stop later release work."""

from __future__ import annotations

from argparse import Namespace
from collections.abc import Sequence
from pathlib import Path
from typing import Literal, NoReturn, cast

import pytest

from devtools.checks import native_quality_stages, pyright_runner, release
from devtools.runs import EvidenceRun
from tests.support.quality_config import stub_quality_admission


def _true(*_args: object, **_kwargs: object) -> bool:
    return True


def _false(*_args: object, **_kwargs: object) -> bool:
    return False


def _noop(*_args: object, **_kwargs: object) -> None:
    pass


def _forbidden(*_args: object, **_kwargs: object) -> NoReturn:
    pytest.fail("later stage ran after failure")


class Run:
    def __init__(self, root: Path, **_kwargs: object) -> None:
        self.root = root
        self.path = root
        self.manifest = {"outcome": "running"}
        self.events: list[object] = []

    def __enter__(self) -> Run:
        return self

    def __exit__(self, *_args: object) -> Literal[False]:
        return False

    def record(self, event: object) -> None:
        self.events.append(event)

    def finish(self, status: str) -> None:
        self.manifest["outcome"] = status


def test_proof_index_failure_stops_following_native_and_package(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    run = Run(tmp_path)
    seen: list[str] = []

    def execute(_run: object, name: str, *_args: object, **_kwargs: object) -> bool:
        seen.append(name)
        return name != "proof-index"

    def violations(_root: Path) -> list[str]:
        return []

    stub_quality_admission(monkeypatch)
    monkeypatch.setattr(release, "python_toolchain_violations", violations)
    monkeypatch.setattr(release, "execute", execute)
    monkeypatch.setattr(release, "run_pyright_quality", _true)
    monkeypatch.setattr(native_quality_stages, "native_quality_stages", _forbidden)
    assert not release.quality(cast(EvidenceRun, run))
    assert seen[-1] == "proof-index" and "package" not in seen


@pytest.mark.parametrize("acceptance", (False, True))
def test_quality_failure_stops_pytest_and_acceptance(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, acceptance: bool
) -> None:
    from devtools.checks import durable_receipts

    root = tmp_path / "repo"
    root.mkdir()
    options = Namespace(
        output_dir=tmp_path / "receipt",
        suite="python",
        workers=1,
        select=[],
        timings=[],
        profile=False,
        unit_only=False,
    )
    monkeypatch.setattr(release, "EvidenceRun", Run)

    def store(_repo: Path) -> Path:
        return tmp_path

    def durable_path(path: Path, _repo: Path) -> Path:
        return path

    monkeypatch.setattr(durable_receipts, "ensure_private_run_store", store)
    monkeypatch.setattr(durable_receipts, "require_durable_receipt_root", durable_path)
    monkeypatch.setattr(release, "record_lane_contract", _noop)
    monkeypatch.setattr(release, "quality", _false)
    monkeypatch.setattr(release, "acceptance_native", _forbidden)
    monkeypatch.setattr(release, "pytest_suite", _forbidden)
    status, run = release.run_release(root, root, options, acceptance)
    assert status == 1 and run.manifest["outcome"] == "failed"


def test_pyright_failure_stops_later_batches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    run = Run(tmp_path)
    sources = (tmp_path / "a.py", tmp_path / "b.py")
    seen: list[str] = []

    def execute(_run: object, name: str, *_args: object, **_kwargs: object) -> bool:
        seen.append(name)
        return False

    def discover(_root: Path) -> tuple[Path, ...]:
        return sources

    def batches(_sources: tuple[Path, ...]) -> tuple[tuple[Path, ...], ...]:
        return ((sources[0],), (sources[1],))

    def version(_root: Path) -> str:
        return "1"

    def entrypoint(_root: Path) -> Path:
        return Path("/entry")

    def command(*_args: object, **_kwargs: object) -> tuple[str, ...]:
        return ("node",)

    def diagnostics(**_kwargs: object) -> tuple[None, bool, str]:
        return None, False, "failed"

    monkeypatch.setattr(pyright_runner, "pyright_sources", discover)
    monkeypatch.setattr(
        pyright_runner,
        "pyright_batches",
        batches,
    )
    monkeypatch.setattr(pyright_runner, "node_executable", lambda: Path("/node"))

    def node_hash(_path: Path) -> str:
        return "a" * 64

    monkeypatch.setattr(pyright_runner, "node_digest", node_hash)
    monkeypatch.setattr(pyright_runner, "pinned_pyright_version", version)
    monkeypatch.setattr(pyright_runner, "pyright_entrypoint", entrypoint)
    monkeypatch.setattr(pyright_runner, "pyright_command", command)
    monkeypatch.setattr(pyright_runner, "capture_batch_diagnostics", diagnostics)
    monkeypatch.setattr(pyright_runner, "_write_report", _noop)
    assert not pyright_runner.run_pyright_quality(
        cast(EvidenceRun, run), execute=cast(pyright_runner.ExecuteCommand, execute)
    )
    assert seen == ["pyright-0001"]


def test_parallel_quality_stops_after_proof_index_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import quality_workers
    from devtools.checks.release_workers import Job, JobResult

    calls: list[tuple[str, ...]] = []

    class Pool:
        def __init__(self, _scratch: Path) -> None:
            pass

        def run(self, jobs: Sequence[Job], _limit: int) -> tuple[JobResult, ...]:
            names = tuple(job.directory.name for job in jobs)
            calls.append(names)
            return tuple(JobResult(name, 1, 0.1) for name in names)

    monkeypatch.setattr(quality_workers, "WorkerPool", Pool)

    def worker_limit(_workers: int) -> int:
        return 2

    monkeypatch.setattr(quality_workers, "worker_limit", worker_limit)
    result = quality_workers.run_quality_plan(
        {
            "scratch": str(tmp_path),
            "workers": 2,
            "commands": [("ruff", ("ruff",)), ("proof-index", ("proof",))],
        },
        tmp_path,
    )
    assert result == 1
    assert calls == [("proof-index",)]


@pytest.mark.parametrize("tool", ("mypy", "pyright", "ruff"))
def test_weak_quality_overlay_stops_before_workers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, tool: str
) -> None:
    from devtools.checks import toolchain_policy

    config = {
        "mypy": "strict = false",
        "pyright": 'typeCheckingMode = "basic"',
        "ruff": 'lint.select = ["F"]',
    }
    settings = {
        "mypy": "strict = true",
        "pyright": 'typeCheckingMode = "strict"',
        "ruff": "",
    }
    settings[tool] = config[tool]
    (tmp_path / "pyproject.toml").write_text(
        "".join(f"[tool.{name}]\n{body}\n" for name, body in settings.items())
    )

    def pinned(_root: Path) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(toolchain_policy, "python_toolchain_violations", pinned)
    monkeypatch.setattr(release, "execute", _forbidden)
    run = Run(tmp_path)
    assert not release.quality(cast(EvidenceRun, run))
    assert "invalid Python quality overlay" in str(run.events)

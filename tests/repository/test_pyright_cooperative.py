"""A suspended Pyright sweep cannot report complete coverage early."""

import json
from pathlib import Path
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

from devtools.checks import pyright_runner as runner
from devtools.runs import EvidenceRun


def test_cooperative_sweep_matches_synchronous_receipt(tmp_path: Path) -> None:
    files = tuple(tmp_path / f"{i}.py" for i in range(2))
    (tmp_path / "pyright-bundled-verify.log").write_text(
        json.dumps({"node_sha256": "a" * 64})
    )
    rows: list[dict[str, object]] = []
    run = cast(
        EvidenceRun, SimpleNamespace(root=tmp_path, path=tmp_path, record=rows.append)
    )

    def execute(run: EvidenceRun, name: str, *_args: object, **_kwargs: object) -> bool:
        (run.path / f"{name}.json").write_text(
            json.dumps({"process_outcome": "completed"})
        )
        return True

    with (
        patch.object(runner, "pyright_sources", return_value=files),
        patch.object(runner, "pyright_batches", return_value=[(f,) for f in files]),
        patch.object(runner, "node_executable", return_value="/node"),
        patch.object(runner, "node_digest", return_value="a" * 64),
        patch.object(runner, "pinned_pyright_version", return_value="1"),
        patch.object(runner, "pyright_entrypoint", return_value="/pyright"),
        patch.object(runner, "pyright_command", return_value=("/node",)),
        patch.object(
            runner, "capture_batch_diagnostics", return_value=({}, True, None)
        ),
        patch.object(runner, "validate_pyright_output", return_value=({}, None)),
        patch.object(runner, "file_sha256", return_value="test-digest"),
        patch.object(runner, "diagnostics_are_clean", return_value=True),
    ):
        iterator = runner.iter_pyright_quality(run, execute=execute, acceptance=True)
        for index in range(1, 3):
            assert next(iterator) == f"pyright-{index:04d}"
            assert rows[-1]["outcome"] == "clean"
            assert not json.loads((tmp_path / "pyright-diagnostics.json").read_text())[
                "complete"
            ]
        try:
            next(iterator)
        except StopIteration as finished:
            assert finished.value is True
        else:
            raise AssertionError("sweep did not finish")
        expected = list(rows)
        rows.clear()
        assert runner.run_pyright_quality(run, execute=execute, acceptance=True)
        assert rows == expected


def test_noncooperative_acceptance_rejects_changed_node(tmp_path: Path) -> None:
    files = (tmp_path / "a.py",)
    rows: list[dict[str, object]] = []
    run = cast(
        EvidenceRun, SimpleNamespace(root=tmp_path, path=tmp_path, record=rows.append)
    )
    (tmp_path / "pyright-bundled-verify.log").write_text(
        json.dumps({"node_sha256": "a" * 64})
    )
    calls: list[str] = []

    def execute(run: EvidenceRun, name: str, *_args: object, **_kwargs: object) -> bool:
        calls.append(name)
        return True

    with (
        patch.object(runner, "pyright_sources", return_value=files),
        patch.object(runner, "pyright_batches", return_value=(files,)),
        patch.object(runner, "node_executable", return_value=Path("/node")),
        patch.object(runner, "node_digest", return_value="b" * 64),
        patch.object(runner, "pinned_pyright_version", return_value="1.1.414"),
        patch.object(runner, "pyright_entrypoint", return_value=Path("/pyright")),
    ):
        assert not runner.run_pyright_quality(run, execute=execute, acceptance=True)
    assert calls == []
    assert rows[-1]["outcome"] == "unavailable"
    assert (
        json.loads((tmp_path / "pyright-diagnostics.json").read_text())["complete"]
        is False
    )

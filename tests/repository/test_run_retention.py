"""Reclaim only reproducible bytecode from inactive run outputs."""

from __future__ import annotations

import json
import py_compile
import sys
from pathlib import Path

import pytest

from devtools.checks.run_retention import bytecode_candidates, remove_candidates


def _bytecode(directory: Path, name: str = "module") -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    (directory / f"{name}.py").write_text("value = 1\n")
    cache = directory / "__pycache__"
    cache.mkdir(exist_ok=True)
    result = cache / f"{name}.{sys.implementation.cache_tag}.pyc"
    py_compile.compile(str(directory / f"{name}.py"), cfile=str(result), doraise=True)
    return result


def test_candidates_keep_unverifiable_content_and_running_evidence(
    tmp_path: Path,
) -> None:
    retained = _bytecode(tmp_path / "complete")
    orphan = tmp_path / "complete" / "__pycache__" / "orphan.cpython-314.pyc"
    orphan.write_bytes(b"unique")
    source_link = tmp_path / "complete" / "link.py"
    source_link.symlink_to(tmp_path / "complete" / "module.py")
    linked_cache = orphan.with_name("link.cpython-314.pyc")
    linked_cache.write_bytes(b"link")
    running = _bytecode(tmp_path / "running")
    (tmp_path / "running" / "manifest.json").write_text(
        json.dumps({"outcome": "running"})
    )
    paths = {candidate.path for candidate in bytecode_candidates(tmp_path)}
    assert paths == {str(retained.relative_to(tmp_path))}
    assert running.exists() and orphan.exists() and linked_cache.exists()


def test_foreign_or_stale_bytecode_is_retained(tmp_path: Path) -> None:
    bytecode = _bytecode(tmp_path)
    (tmp_path / "module.py").write_text("source no longer matches\n")
    assert bytecode_candidates(tmp_path) == ()
    assert bytecode.exists()


def test_apply_rechecks_snapshot_and_preserves_sources(tmp_path: Path) -> None:
    target = _bytecode(tmp_path)
    plan = bytecode_candidates(tmp_path)
    target.write_bytes(b"changed since dry run")
    with pytest.raises(ValueError, match="inventory changed"):
        remove_candidates(tmp_path, plan)
    assert target.exists()
    target = _bytecode(tmp_path)
    plan = bytecode_candidates(tmp_path)
    expected_size = target.stat().st_size
    assert remove_candidates(tmp_path, plan) == expected_size
    assert not target.exists()
    assert (tmp_path / "module.py").read_text() == "value = 1\n"


def test_inactive_process_check_rejects_open_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import devtools.checks.run_retention as retention

    _bytecode(tmp_path)
    plan = bytecode_candidates(tmp_path)

    def active(_run: Path) -> None:
        raise ValueError("a process still references the run")

    monkeypatch.setattr(retention, "_require_inactive", active)
    with pytest.raises(ValueError, match="still references"):
        remove_candidates(tmp_path, plan)
    assert (tmp_path / plan[0].path).exists()

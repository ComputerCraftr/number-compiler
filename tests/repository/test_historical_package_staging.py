"""Exercise the private staging sweep with isolated development directories."""

import os
from pathlib import Path
from typing import Any

import pytest

from devtools.maintenance import historical_package_staging as stage


@pytest.mark.parametrize(
    "fault", ["clean", "active", "alias", "replaced", "interrupted", "unexpected"]
)
def test_stage_retirement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    repo = tmp_path / "repo"
    scope = tmp_path / "cache"
    name = "train-012345abc-pure-11"
    target = scope / name
    history = tmp_path / "number-compiler-local-evidence"
    for directory in (
        repo / "results",
        tmp_path / "number-compiler-run-archive",
        history,
        target,
    ):
        directory.mkdir(parents=True)
    receipt = history / "review.json"
    artifact = target / "wheel"
    artifact.write_bytes(b"staged")

    def certify(_repo: Path, d: Path) -> tuple[dict[str, Any], dict[str, list[int]]]:
        if set(d.iterdir()) != {artifact}:
            raise ValueError("foreign input")
        info = d.lstat()
        return {"allocated": 4096, "logical": 6, "entries": 2}, {
            ".": [info.st_dev, info.st_ino],
            "wheel": [artifact.stat().st_size],
        }

    def usage(_scope: Path, *, held_directory: tuple[int, Path]) -> tuple[str, ...]:
        return (name + "/wheel",) if fault == "active" else ()

    monkeypatch.setattr(stage, "certify", certify)
    monkeypatch.setattr(stage, "paths_in_use", usage)
    plan = stage.run_batch(repo, scope, receipt)
    with pytest.raises(ValueError, match="wrong intent"):
        stage.run_batch(repo, scope, receipt, "0" * 64)
    if fault == "alias":
        (repo / "results" / "consumer").symlink_to(target)
    if fault == "replaced":
        artifact.write_bytes(b"edited file")
    if fault == "unexpected":
        (target / "input").touch()
    if fault == "interrupted":
        sync = os.fsync

        def interrupt(fd: int) -> None:
            sync(fd)
            if not target.exists():
                raise InterruptedError

        with monkeypatch.context() as patch:
            patch.setattr(os, "fsync", interrupt)
            with pytest.raises(InterruptedError):
                stage.run_batch(repo, scope, receipt, plan["digest"])
    result = stage.run_batch(repo, scope, receipt, plan["digest"])
    held = fault not in ("clean", "interrupted")
    assert artifact.exists() == held and (name in result["held"]) == held
    assert result["allocated"] == (0 if held else 4096)
    assert (
        not result["valid_acceptance"] and not receipt.with_suffix(".intent").exists()
    )

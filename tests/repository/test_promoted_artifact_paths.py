"""Promoted evidence must remain beneath its authenticated root."""

import hashlib
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.artifact_promotion import verify_promoted_artifact
from devtools.checks.durable_receipts import AnchoredRun
from devtools.runs import EvidenceRun
from tests.support.private_attributes import set_private_test_attribute


def test_promoted_artifact_rejects_changed_content_and_linked_parent(
    tmp_path: Path,
) -> None:
    directory = tmp_path / "workers"
    directory.mkdir()
    artifact = directory / "summary.json"
    artifact.write_bytes(b"validated")
    digest = hashlib.sha256(b"validated").hexdigest()
    verify_promoted_artifact(tmp_path, "workers/summary.json", digest)

    artifact.write_bytes(b"changed")
    with pytest.raises(ValueError):
        verify_promoted_artifact(tmp_path, "workers/summary.json", digest)
    artifact.write_bytes(b"validated")

    (tmp_path / "alias").symlink_to(directory, target_is_directory=True)
    with pytest.raises(OSError):
        verify_promoted_artifact(tmp_path, "alias/summary.json", digest)
    with pytest.raises(ValueError):
        verify_promoted_artifact(tmp_path, "../workers/summary.json", digest)


def test_promotion_requires_live_run_source(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools import git_source as source_module
    from devtools.checks import artifact_promotion

    class Source:
        def __init__(self, tree: str) -> None:
            self.tree = tree

        def as_dict(self) -> dict[str, object]:
            return {"git_dirty": False, "git_tree": self.tree}

    run = EvidenceRun.__new__(EvidenceRun)
    run.root = tmp_path
    set_private_test_attribute(run, "_durable", cast(AnchoredRun, object()))
    run.manifest = {"git_source_before": Source("expected").as_dict()}
    guard = {
        "command": ["test"],
        "git_source_before": Source("expected").as_dict(),
        "git_source_after": Source("expected").as_dict(),
        "outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
    }

    def wrong_source(_path: Path) -> Source:
        return Source("wrong")

    monkeypatch.setattr(source_module, "git_source", wrong_source)
    with pytest.raises(ValueError, match="live run source"):
        run.promote_tree(tmp_path, {"x": "0" * 64}, guard)
    snapshots = iter((Source("expected"), Source("wrong")))

    def next_source(_path: Path) -> Source:
        return next(snapshots)

    def empty_promotion(*_args: object) -> dict[str, str]:
        return {}

    monkeypatch.setattr(source_module, "git_source", next_source)
    monkeypatch.setattr(artifact_promotion, "promote_artifacts", empty_promotion)
    with pytest.raises(ValueError, match="changed during publication"):
        run.promote_tree(tmp_path, {"x": "0" * 64}, guard)

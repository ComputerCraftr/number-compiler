"""Retry publication only when the prior exact bytes remain authentic."""

import tempfile
from pathlib import Path

import pytest

from devtools.checks.bounded_release_evidence import publish_identical_seal_artifact


def test_published_seal_is_idempotent_and_rejects_changes() -> None:
    repo = Path(__file__).resolve().parents[2]
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="seal-", dir=parent) as name:
        directory = Path(name)
        artifact = directory / "seal.json"
        publish_identical_seal_artifact(artifact, b"first", repo)
        publish_identical_seal_artifact(artifact, b"first", repo)
        with pytest.raises(ValueError):
            publish_identical_seal_artifact(artifact, b"second", repo)
        assert artifact.read_bytes() == b"first"
        artifact.unlink()
        artifact.symlink_to(directory / "absent")
        with pytest.raises((OSError, ValueError)):
            publish_identical_seal_artifact(artifact, b"first", repo)

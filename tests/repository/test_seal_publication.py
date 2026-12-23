"""Retry publication only when the prior exact bytes remain authentic."""

import tempfile
from pathlib import Path

import pytest

from devtools.checks.bounded_release_evidence import _publish_identical


def test_published_seal_is_idempotent_and_rejects_changes() -> None:
    repo = Path(__file__).resolve().parents[2]
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="seal-", dir=parent) as name:
        directory = Path(name)
        artifact = directory / "seal.json"
        _publish_identical(artifact, b"first", repo)
        _publish_identical(artifact, b"first", repo)
        with pytest.raises(ValueError):
            _publish_identical(artifact, b"second", repo)
        assert artifact.read_bytes() == b"first"
        artifact.unlink()
        artifact.symlink_to(directory / "absent")
        with pytest.raises((OSError, ValueError)):
            _publish_identical(artifact, b"first", repo)

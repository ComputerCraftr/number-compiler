"""The diagnostic uses the production runtime snapshot and guard verifier."""

from collections.abc import Callable
from pathlib import Path
from typing import cast

from devtools.checks import pytest_shard_origin as origin
from tests.support.private_attributes import private_test_attribute


def test_runtime_bytecode_mutation_changes_snapshot(tmp_path: Path) -> None:
    snapshot = cast(Callable[[Path], str], private_test_attribute(origin, "_tree"))
    cache = tmp_path / "__pycache__"
    cache.mkdir()
    bytecode = cache / "fixture.pyc"
    bytecode.write_bytes(b"original")
    before = snapshot(tmp_path)
    bytecode.write_bytes(b"changed")
    after = snapshot(tmp_path)
    assert before != after

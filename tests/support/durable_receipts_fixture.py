"""Private receipt storage fixture shared by release tests."""

import tempfile
from collections.abc import Generator
from pathlib import Path

import pytest


@pytest.fixture(autouse=True)
def injected_durable_store(
    monkeypatch: pytest.MonkeyPatch,
) -> Generator[None, None, None]:
    """Exercise release paths in a private persistent store, not pytest scratch."""
    parent = Path.home() / ".local/share/number-compiler/test-receipts"
    parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.TemporaryDirectory(prefix="receipt-", dir=parent) as path:
        monkeypatch.setenv("NUMBER_COMPILER_RECEIPT_ROOT", path)
        yield

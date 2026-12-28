"""Stub shared quality admission in tests that exercise later release stages."""

from contextlib import AbstractContextManager, nullcontext
from pathlib import Path

import pytest

from devtools.checks import toolchain_policy


def stub_quality_admission(monkeypatch: pytest.MonkeyPatch) -> None:
    def admit(_run: object) -> AbstractContextManager[tuple[Path, Path, Path] | None]:
        return nullcontext(
            (Path("ruff.toml"), Path("mypy.ini"), Path("pyrightconfig.json"))
        )

    monkeypatch.setattr(toolchain_policy, "shared_quality_admission", admit)

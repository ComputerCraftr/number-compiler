"""Formatting covers every tracked C++ input, including new directories."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks import native_reverse_quality as quality


def test_format_inventory_tracks_new_sources_and_excludes_c(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda *args, **kwargs: b"new/family/a.cpp\0new/family/a.hpp\0new/family/c.c\0",
    )
    assert quality._format_sources() == [
        Path("new/family/a.cpp"),
        Path("new/family/a.hpp"),
    ]


def test_ignored_or_disabled_format_is_refused(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    source = tmp_path / "new.hpp"
    source.write_text("int value;\n")
    ignored, disabled = True, False

    def run(
        command: tuple[str, ...], **kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        output = str(source) if ignored and "--list-ignored" in command else ""
        if "--dump-config" in command:
            output = f"DisableFormat: {'true' if disabled else 'false'}\n"
        return subprocess.CompletedProcess(command, 0, output, "")

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(ValueError, match="ignored tracked"):
        quality._check_format("clang-format", [source])
    ignored, disabled = False, True
    with pytest.raises(ValueError, match="disables or omits"):
        quality._check_format("clang-format", [source])
    disabled = False
    source.write_text("// clang-format off: no formatting\nint value;\n")
    with pytest.raises(ValueError, match="disabled in"):
        quality._check_format("clang-format", [source])

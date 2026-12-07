"""C++ quality coverage follows tracked sources and real compiler contexts."""

import shutil
import subprocess
import sys
from pathlib import Path
from subprocess import CompletedProcess

import pytest

from devtools.checks import native_reverse_quality as quality


def test_inventory_discovers_tracked_sources_outside_the_old_directories(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    records = b"new/family/action.cpp\0new/family/action.hpp\0new/family/ordinary.c\0"
    monkeypatch.setattr(subprocess, "check_output", lambda *args, **kwargs: records)
    units, headers = quality._tracked_sources()
    assert units == [Path("new/family/action.cpp")]
    assert headers == [Path("new/family/action.hpp")]


def test_header_main_checks_keep_owner_context_and_reject_missing_owner(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    unit = Path("new/family/action.cpp")
    header = Path("new/family/action.hpp")
    missing = Path("new/family/missing.hpp")
    options = ("-std=c++20", "-DPROBE_INPUT")
    context: list[tuple[Path, tuple[str, ...]]] = [(unit, options)]
    calls: list[tuple[str, ...]] = []

    def dependencies(*args: object, **kwargs: object) -> str:
        return "quality: new/family/action.cpp new/family/action.hpp\n"

    def lint(command: tuple[str, ...], *, check: bool) -> CompletedProcess[str]:
        calls.append(command)
        return CompletedProcess(command, 0)

    monkeypatch.setattr(subprocess, "check_output", dependencies)
    monkeypatch.setattr(subprocess, "run", lint)
    assert quality._check_headers("clang++", "clang-tidy", context, [header])
    assert len(calls) == 1
    assert calls[0][2] == str(header)
    assert calls[0][-4:] == (*options, "-x", "c++-header")
    with pytest.raises(ValueError, match="missing.hpp"):
        quality._header_owners("clang++", context, [header, missing])


def test_probe_contexts_keep_distinct_rev10_definitions() -> None:
    root = Path("src/number_compiler/kernels/native_reverse/rev10.cpp")
    dispatch = Path("tests/validation/reversal/native_rev10_dispatch.cpp")
    lowered = Path("tests/validation/reversal/native_rev10_lowered_cap.cpp")
    contexts = quality._contexts([root, dispatch, lowered], ["-std=c++20"])
    variants = [flags for unit, flags in contexts if unit == root]
    assert len(variants) == 3
    assert all("-std=c++20" in flags for flags in variants)
    assert any("-DNUMBER_COMPILER_TEST_MACRO_REFUSAL" in flags for flags in variants)
    assert any("-DNUMBER_COMPILER_TEST_ACTION_CAP" in flags for flags in variants)
    assert "-DNDEBUG" not in dict(contexts)[dispatch]


def test_linux_compiler_still_checks_translation_units_and_headers(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    unit = Path("another/family/action.cpp")
    header = Path("another/family/action.hpp")
    options = ("-std=c++20",)
    commands: list[tuple[str, ...]] = []

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        commands.append(command)
        return CompletedProcess(command, 0)

    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(
        sys, "argv", ["native_reverse_quality", "--linux-compiler", "g++"]
    )
    monkeypatch.setattr(shutil, "which", lambda name: name)
    monkeypatch.setattr(quality, "_tracked_sources", lambda: ([unit], [header]))
    monkeypatch.setattr(quality, "_compile_options", lambda: list(options))
    monkeypatch.setattr(quality, "_verify_format_coverage", lambda *args: None)
    monkeypatch.setattr(quality, "_portable_warnings", lambda compiler: [])
    monkeypatch.setattr(quality, "_verify_include_cleaner", lambda *args: None)
    monkeypatch.setattr(
        quality,
        "_header_owners",
        lambda compiler, contexts, headers: {header: [(unit, options)]},
    )
    monkeypatch.setattr(subprocess, "run", run)
    assert quality.main() == 0
    assert any(command[0] == "g++" and str(unit) in command for command in commands)
    assert any(command[0] == "clang++" and str(unit) in command for command in commands)
    assert any(
        command[0] == "clang-tidy" and str(unit) in command for command in commands
    )
    assert any(
        command[0] == "clang-tidy" and str(header) in command for command in commands
    )


def test_missing_clang_fails_closed(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        sys, "argv", ["native_reverse_quality", "--linux-compiler", "g++"]
    )
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(shutil, "which", lambda name: None)
    assert quality.main() == 1


def test_include_cleaner_rejects_unused_include_in_both_input_kinds(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    checked: list[Path] = []

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        source = Path(command[3])
        checked.append(source)
        assert "#include <string>" in source.read_text()
        return CompletedProcess(
            command, 1, "", "string not used directly [misc-include-cleaner]"
        )

    monkeypatch.setattr(subprocess, "run", run)
    quality._verify_include_cleaner("clang-tidy", ["-std=c++20"], tmp_path)
    assert {path.suffix for path in checked} == {".cpp", ".hpp"}


def test_unformatted_tracked_inputs_fail_quality_on_linux(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    unit = Path("new/family/unformatted.cpp")
    header = Path("new/family/unformatted.hpp")
    commands: list[tuple[str, ...]] = []

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        commands.append(command)
        return CompletedProcess(command, 1 if command[0] == "clang-format" else 0)

    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(sys, "argv", ["quality", "--linux-compiler", "g++"])
    monkeypatch.setattr(shutil, "which", lambda name: name)
    monkeypatch.setattr(quality, "_tracked_sources", lambda: ([unit], [header]))
    monkeypatch.setattr(quality, "_compile_options", lambda: ["-std=c++20"])
    monkeypatch.setattr(quality, "_verify_format_coverage", lambda *args: None)
    monkeypatch.setattr(quality, "_portable_warnings", lambda compiler: [])
    monkeypatch.setattr(quality, "_verify_include_cleaner", lambda *args: None)
    monkeypatch.setattr(quality, "_check_headers", lambda *args: True)
    monkeypatch.setattr(subprocess, "run", run)
    assert quality.main() == 1
    formatting = next(command for command in commands if command[0] == "clang-format")
    assert formatting == (
        "clang-format",
        "--dry-run",
        "--Werror",
        str(unit),
        str(header),
    )
    assert any(
        command[0] == "clang-tidy" and str(unit) in command for command in commands
    )


def test_missing_clang_format_fails_closed(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["quality"])
    monkeypatch.setattr(
        shutil, "which", lambda name: None if name == "clang-format" else name
    )
    monkeypatch.setattr(quality, "_tracked_sources", lambda: ([Path("a.cpp")], []))
    monkeypatch.setattr(quality, "_compile_options", lambda: ["-std=c++20"])
    assert quality.main() == 1


def test_format_coverage_refuses_ignored_and_disabled_inputs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    source = tmp_path / "new" / "action.hpp"
    source.parent.mkdir()
    source.write_text("int value;\n")
    ignored = True
    disabled = False

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        output = str(source) if ignored and "--list-ignored" in command else ""
        if "--dump-config" in command:
            output = f"DisableFormat: {'true' if disabled else 'false'}\n"
        return CompletedProcess(command, 0, output, "")

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(ValueError, match="ignored tracked inputs"):
        quality._verify_format_coverage("clang-format", [source])
    ignored = False
    disabled = True
    with pytest.raises(ValueError, match="disables or omits"):
        quality._verify_format_coverage("clang-format", [source])
    disabled = False
    source.write_text("// clang-format off: no formatting\nint value;\n")
    with pytest.raises(ValueError, match="disabled in"):
        quality._verify_format_coverage("clang-format", [source])
    source.write_text("int value;\n")
    quality._verify_format_coverage("clang-format", [source])


def test_format_only_runs_without_compilers_or_tidy(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    unit = Path("new/family/action.cpp")
    header = Path("new/family/action.hpp")
    calls: list[tuple[str, ...]] = []

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        calls.append(command)
        return CompletedProcess(command, 0)

    monkeypatch.setattr(sys, "argv", ["quality", "--format-only"])
    monkeypatch.setattr(
        shutil, "which", lambda name: name if name == "clang-format" else None
    )
    monkeypatch.setattr(quality, "_tracked_sources", lambda: ([unit], [header]))
    monkeypatch.setattr(quality, "_verify_format_coverage", lambda *args: None)
    monkeypatch.setattr(subprocess, "run", run)
    assert quality.main() == 0
    assert calls == [("clang-format", "--dry-run", "--Werror", str(unit), str(header))]

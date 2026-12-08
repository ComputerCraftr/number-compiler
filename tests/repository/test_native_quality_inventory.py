"""C++ quality coverage follows tracked sources and real compiler contexts."""

import json
import shutil
import subprocess
import sys
import sysconfig
from pathlib import Path
from subprocess import CompletedProcess
from types import SimpleNamespace

import pytest

from devtools.checks import native_reverse_quality as quality
from devtools.checks import release_workers
from number_compiler.kernels._native_build import CXX_STANDARD


def test_inventory_discovers_tracked_sources_outside_the_old_directories(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    records = b"new/family/action.cpp\0new/family/action.hpp\0new/family/ordinary.c\0"
    monkeypatch.setattr(subprocess, "check_output", lambda *args, **kwargs: records)
    units, headers = quality._tracked_sources()
    assert units == [Path("new/family/action.cpp"), Path("new/family/ordinary.c")]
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

    def dependencies(*args: object, **kwargs: object) -> str:
        return "quality: new/family/action.cpp new/family/action.hpp\n"

    monkeypatch.setattr(subprocess, "check_output", dependencies)
    commands = quality._quality_commands(
        "clang++",
        "clang-tidy",
        context,
        [header],
        ["clang++"],
        {"clang++": []},
        tmp_path,
        tmp_path / "sdk.json",
    )
    header_command = next(
        command for name, command in commands if name.startswith("header-")
    )
    assert str(header) in header_command
    assert f"--vfsoverlay={tmp_path / 'sdk.json'}" in header_command
    assert header_command[-4:] == (*options, "-x", "c++-header")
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


def test_shared_swar_probe_uses_its_real_include_search_order() -> None:
    unit = Path("tests/validation/reversal/native_shared_swar.cpp")
    options = quality._unit_options(unit, ["-std=c++20"])
    first = options.index("-I")
    assert Path(options[first + 1]).name == "native_common"
    assert options[first + 2] == "-I"
    assert Path(options[first + 3]).name == "native_reverse"


def test_unsigned_limb_probe_uses_its_real_include_context() -> None:
    unit = Path("tests/validation/antihydra/native_unsigned_limbs.cpp")
    options = quality._unit_options(unit, ["-std=c++20"])
    assert options.count("-I") == 1
    assert Path(options[options.index("-I") + 1]).name == "native_common"


@pytest.mark.parametrize("format_status", [0, 1])
def test_linux_quality_checks_tracked_inputs_and_format_status(
    monkeypatch: pytest.MonkeyPatch,
    format_status: int,
) -> None:
    unit = Path("another/family/action.cpp")
    header = Path("another/family/action.hpp")
    options = ("-std=c++20",)
    commands: list[tuple[str, ...]] = []

    def run(command: tuple[str, ...], **kwargs: object) -> CompletedProcess[str]:
        commands.append(command)
        return CompletedProcess(
            command, format_status if command[0] == "clang-format" else 0
        )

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
    monkeypatch.setattr(quality, "_verify_identifier_length", lambda *args: None)
    monkeypatch.setattr(
        quality, "_python_header_overlay", lambda root, **kwargs: root / "sdk.json"
    )
    monkeypatch.setattr(quality, "_verify_python_header_exports", lambda *args: None)
    monkeypatch.setattr(
        quality,
        "_header_owners",
        lambda compiler, contexts, headers: {header: [(unit, options)]},
    )
    monkeypatch.setattr(subprocess, "run", run)

    def execute(
        plan: list[tuple[str, tuple[str, ...]]], scratch: Path, *args: object
    ) -> bool:
        commands.extend(command for _, command in plan)
        return True

    monkeypatch.setattr(quality, "_execute_quality_commands", execute)
    assert quality.main() == format_status
    assert ("clang-format", "--dry-run", "--Werror", str(unit), str(header)) in commands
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
        assert "#include" in source.read_text()
        return CompletedProcess(
            command, 1, "", "string unused.h not used directly [misc-include-cleaner]"
        )

    monkeypatch.setattr(subprocess, "run", run)
    quality._verify_include_cleaner("clang-tidy", ["-std=c++20"], tmp_path)
    assert {path.suffix for path in checked} == {".cpp", ".hpp", ".c", ".h"}


def test_python_umbrella_annotations_preserve_system_include_ownership(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    sdk = tmp_path / "sdk"
    sdk.mkdir()
    original = sdk / "Python.h"
    original.write_text('#include <stdio.h>\n#include "object.h"\n')
    monkeypatch.setattr(sysconfig, "get_path", lambda layout: str(sdk))
    path = quality._python_header_overlay(tmp_path)
    files = json.loads(path.read_text())["roots"]
    assert [entry["name"] for entry in files] == [str(original)]
    patched = Path(files[0]["external-contents"]).read_text().splitlines()
    assert patched == [
        "#include <stdio.h>",
        '#include "object.h" // IWYU pragma: export',
    ]
    assert original.read_text().splitlines() == [
        "#include <stdio.h>",
        '#include "object.h"',
    ]
    original.write_text('#include <stdio.h>\n#include "another.h"\n')
    assert quality._python_header_overlay(tmp_path).name != path.name


def test_darwin_public_stdlib_overlay_is_narrow_and_source_bound(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    python_sdk = tmp_path / "python"
    python_sdk.mkdir()
    (python_sdk / "Python.h").write_text('#include "object.h"\n')
    sdk = tmp_path / "darwin"
    public = sdk / "usr/include/stdlib.h"
    public.parent.mkdir(parents=True)
    public.write_text("#include <_stdlib.h>\n#include <xlocale/_stdlib.h>\n")
    wrapper = tmp_path / "libcxx/stdlib.h"
    wrapper.parent.mkdir()
    wrapper.write_text("#include_next <stdlib.h>\n#include <vector>\n")
    monkeypatch.setattr(sysconfig, "get_path", lambda layout: str(python_sdk))
    overlay = quality._python_header_overlay(
        tmp_path, darwin_sdk=sdk, darwin_wrapper=wrapper
    )
    roots = json.loads(overlay.read_text())["roots"]
    stdlib = next(entry for entry in roots if entry["name"] == str(public))
    assert Path(stdlib["external-contents"]).read_text().splitlines() == [
        "#include <_stdlib.h> // IWYU pragma: export",
        "#include <xlocale/_stdlib.h>",
    ]
    assert public.read_text().splitlines() == [
        "#include <_stdlib.h>",
        "#include <xlocale/_stdlib.h>",
    ]
    wrapped = next(entry for entry in roots if entry["name"] == str(wrapper))
    assert Path(wrapped["external-contents"]).read_text().splitlines() == [
        "#include_next <stdlib.h> // IWYU pragma: export",
        "#include <vector>",
    ]
    assert wrapper.read_text().splitlines() == [
        "#include_next <stdlib.h>",
        "#include <vector>",
    ]
    assert not any(entry["name"].endswith("/_stdlib.h") for entry in roots)
    wrapper.write_text("#include <stdlib.h>\n")
    with pytest.raises(ValueError, match="cannot identify C\\+\\+ stdlib export"):
        quality._python_header_overlay(tmp_path, darwin_sdk=sdk, darwin_wrapper=wrapper)
    public.write_text("#include <another.h>\n")
    with pytest.raises(ValueError, match="cannot identify Darwin stdlib export"):
        quality._python_header_overlay(tmp_path, darwin_sdk=sdk)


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


def test_plan_checks_each_distinct_header_context_once(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    unit, other, header = Path("a.cpp"), Path("b.cpp"), Path("shared.hpp")
    first = ("-std=c++20", "-DFIRST")
    second = ("-std=c++20", "-DSECOND")
    contexts: list[tuple[Path, tuple[str, ...]]] = [(unit, first), (other, second)]
    monkeypatch.setattr(
        quality,
        "_header_owners",
        lambda *args: {header: [(unit, first), (other, second), (other, first)]},
    )
    commands = quality._quality_commands(
        "clang++",
        "clang-tidy",
        contexts,
        [header],
        ["clang++", "g++"],
        {"clang++": [], "g++": []},
        tmp_path,
        tmp_path / "sdk.json",
    )
    names = [name for name, _ in commands]
    assert len(names) == len(set(names)) == 8
    assert [name.split("-")[0] for name in names[:3]] == [
        "compile",
        "unit",
        "header",
    ]
    header_commands = [
        command for name, command in commands if name.startswith("header-")
    ]
    assert len(header_commands) == 2
    assert all(str(header) in command for command in header_commands)
    assert {command[-3] for command in header_commands} == {"-DFIRST", "-DSECOND"}


def _stub_quality_worker(
    monkeypatch: pytest.MonkeyPatch, path: Path, pool: type[object]
) -> None:
    monkeypatch.setattr(quality, "report_run", lambda: SimpleNamespace(path=path))
    monkeypatch.setattr(release_workers, "WorkerPool", pool)
    monkeypatch.setattr(release_workers, "worker_limit", lambda requested: 1)


def test_quality_receipt_rejects_missing_worker_result(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    class IncompletePool:
        def __init__(self, scratch: Path) -> None:
            pass

        def run(self, jobs: object, limit: int, **kwargs: object) -> tuple[()]:
            return ()

    _stub_quality_worker(monkeypatch, tmp_path, IncompletePool)
    with pytest.raises(ValueError, match="coverage is incomplete"):
        quality._execute_quality_commands(
            [("unit-0000", ("clang-tidy", "a.cpp"))], tmp_path
        )


def test_quality_receipt_retains_completed_jobs_after_interruption(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    class InterruptedPool:
        def __init__(self, scratch: Path) -> None:
            pass

        def run(self, jobs: object, limit: int, *, on_result: object) -> tuple[()]:
            assert callable(on_result)
            on_result(release_workers.JobResult("unit-0000", 1, 0.25))
            raise RuntimeError("interrupted")

    _stub_quality_worker(monkeypatch, tmp_path, InterruptedPool)
    with pytest.raises(RuntimeError, match="interrupted"):
        quality._execute_quality_commands(
            [("unit-0000", ("clang-tidy", "a.cpp"))], tmp_path
        )
    records = json.loads(
        (tmp_path / "native-quality-workers" / "outcomes.json").read_text()
    )
    assert records == [{"name": "unit-0000", "returncode": 1, "wall_seconds": 0.25}]


def test_deterministic_shards_preserve_complete_disjoint_plan(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    class CompletePool:
        def __init__(self, scratch: Path) -> None:
            pass

        def run(
            self, jobs: object, limit: int, *, on_result: object
        ) -> tuple[object, ...]:
            assert isinstance(jobs, list) and callable(on_result)
            results = tuple(
                release_workers.JobResult(job.directory.name, 0, 0.1) for job in jobs
            )
            for result in results:
                on_result(result)
            return results

    monkeypatch.setattr(release_workers, "WorkerPool", CompletePool)
    monkeypatch.setattr(release_workers, "worker_limit", lambda requested: 1)
    receipts = []
    for index in range(2):
        run = tmp_path / str(index)
        run.mkdir()
        monkeypatch.setattr(
            quality, "report_run", lambda run=run: SimpleNamespace(path=run)
        )
        scratch = tmp_path / f"scratch-{index}"
        commands: list[tuple[str, tuple[str, ...]]] = [
            (f"compile-{n}", ("/usr/bin/true", "-o", str(scratch / f"{n}.o")))
            for n in range(4)
        ]
        assert quality._execute_quality_commands(
            commands, scratch, index, 2, "/usr/bin/true"
        )
        receipts.append(
            json.loads((run / "native-quality-workers" / "shard.json").read_text())
        )
    assert receipts[0]["plan_sha256"] == receipts[1]["plan_sha256"]
    assert receipts[0]["jobs"] == ["compile-0", "compile-2"]
    assert receipts[1]["jobs"] == ["compile-1", "compile-3"]
    assert receipts[0]["tool_sha256"] == receipts[1]["tool_sha256"]


def test_c_unit_and_shared_header_keep_real_language_contexts(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    c = Path("new/bridge.c")
    cpp = Path("new/consumer.cpp")
    header = Path("new/bridge.h")
    contexts = quality._contexts([c, cpp], [CXX_STANDARD])
    assert dict(contexts)[c] == ("-std=c17", "-x", "c")
    assert dict(contexts)[cpp] == (CXX_STANDARD,)
    monkeypatch.setattr(quality, "_header_owners", lambda *args: {header: contexts})
    commands = quality._quality_commands(
        "clang++",
        "clang-tidy",
        contexts,
        [header],
        ["clang++"],
        {"clang++": [], "clang++\0c": []},
        tmp_path,
        tmp_path / "sdk.json",
    )
    header_commands = [
        command for name, command in commands if name.startswith("header-")
    ]
    assert len(header_commands) == 2
    assert {command[-1] for command in header_commands} == {"c-header", "c++-header"}
    c_compile = next(command for name, command in commands if name == "compile-0000-0")
    assert "-std=c17" in c_compile and "-std=c++20" not in c_compile


def test_c_context_compiles_as_c_and_rejects_cpp_mode(tmp_path: Path) -> None:
    compiler = shutil.which("clang++")
    assert compiler is not None, "clang++ is required by the native quality gate"
    source = tmp_path / "language.c"
    source.write_text(
        '#ifdef __cplusplus\n#error "C source compiled as C++"\n#endif\n'
        "int c_language_control(void) { return 0; }\n"
    )
    flags = quality._unit_options(source, [CXX_STANDARD])
    # Use the same per-unit options issued by the quality plan.
    actual = subprocess.run(
        (compiler, *flags, "-fsyntax-only", str(source)), capture_output=True
    )
    wrong = subprocess.run(
        (compiler, "-x", "c++", CXX_STANDARD, "-fsyntax-only", str(source)),
        capture_output=True,
    )
    assert actual.returncode == 0, actual.stderr.decode()
    assert wrong.returncode != 0
    assert b"C source compiled as C++" in wrong.stderr


def test_c_warning_probe_keeps_supported_pedantic() -> None:
    compiler = shutil.which("clang++")
    assert compiler is not None, "clang++ is required by the native quality gate"
    assert "-Wpedantic" in quality._portable_warnings(compiler, "c")

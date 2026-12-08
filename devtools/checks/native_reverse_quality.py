"""Check the optional C++20 kernels with compiler-specific diagnostics."""

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import sysconfig
from itertools import zip_longest
from pathlib import Path

from devtools.runs import report_run, run_reported
from number_compiler.kernels._native_build import (
    CXX_STANDARD,
    NATIVE_HEADER_SUFFIXES,
    NATIVE_SOURCE_SUFFIXES,
)

_FORMAT_OFF = re.compile(r"(?:/\*|//)\s*clang-format\s+off\b")
_PYTHON_UMBRELLA_INCLUDE = re.compile(
    r'^([ \t]*#[ \t]*include[ \t]+"[^"]+")[ \t]*$', re.MULTILINE
)
_PYTHON_VISIBILITY_INCLUDE = re.compile(
    r'^([ \t]*#[ \t]*include[ \t]+"exports\.h")[ \t]*$', re.MULTILINE
)
_DARWIN_STDLIB_INCLUDE = re.compile(
    r"^([ \t]*#[ \t]*include[ \t]+<_stdlib\.h>)[ \t]*$", re.MULTILINE
)
_CXX_STDLIB_INCLUDE = re.compile(
    r"^([ \t]*#[ \t]*include_next[ \t]+<stdlib\.h>)[ \t]*$", re.MULTILINE
)
_REVERSE_HEADERS = Path("src/number_compiler/kernels/native_reverse")
_COMMON_HEADERS = Path("src/number_compiler/kernels/native_common")
_SHARED_SWAR = Path("tests/validation/reversal/native_shared_swar.cpp")
_UNSIGNED_LIMBS = Path("tests/validation/antihydra/native_unsigned_limbs.cpp")
_PROBE_DEFINES = {
    Path("tests/validation/reversal/native_cartier_cap.cpp"): (
        "NUMBER_COMPILER_TEST_ACTION_CAP",
    ),
    Path("tests/validation/reversal/native_dense_macro_leaf.cpp"): (
        "NUMBER_COMPILER_TEST_MACRO_REFUSAL",
    ),
    Path("tests/validation/reversal/native_rev10_dispatch.cpp"): (
        "NUMBER_COMPILER_REV10_DISPATCH_TEST",
        "NUMBER_COMPILER_TEST_MACRO_REFUSAL",
    ),
    Path("tests/validation/reversal/native_rev10_lowered_cap.cpp"): (
        "NUMBER_COMPILER_REV10_DISPATCH_TEST",
        "NUMBER_COMPILER_TEST_ACTION_CAP",
    ),
}
_COMMON_WARNINGS = (
    "-Wall",
    "-Wextra",
    "-Wpedantic",
    "-Wcast-qual",
    "-Wconversion",
    "-Wdouble-promotion",
    "-Wfloat-equal",
    "-Wformat=2",
    "-Wimplicit-fallthrough",
    "-Wpointer-arith",
    "-Wsign-conversion",
    "-Wswitch-enum",
    "-Wundef",
    "-Wunused-but-set-parameter",
    "-Wunused-but-set-variable",
    "-Wunused-const-variable",
    "-Wunused-function",
    "-Wunused-local-typedefs",
    "-Wunused-macros",
    "-Wunused-parameter",
    "-Wunused-value",
    "-Wunused-variable",
    "-Wvla",
    "-Wwrite-strings",
)
_CLANG_WARNINGS = (
    "-Wcast-align",
    "-Wmissing-prototypes",
    "-Wnewline-eof",
    "-Wnull-dereference",
    "-Wshadow-all",
    "-Wunreachable-code",
    "-Wunreachable-code-break",
    "-Wunreachable-code-return",
    "-Wunused-lambda-capture",
    "-Wunused-private-field",
    "-Wunneeded-internal-declaration",
)
_GCC_WARNINGS = (
    "-Wcast-align=strict",
    "-Wduplicated-branches",
    "-Wduplicated-cond",
    "-Wformat-overflow=2",
    "-Wformat-truncation=2",
    "-Wlogical-op",
    "-Wmissing-declarations",
    "-Wshadow=local",
    "-Wstringop-overflow=4",
)


def _compile_options() -> list[str]:
    options = [CXX_STANDARD, "-fPIC", "-DPY_SSIZE_T_CLEAN"]
    python_headers = dict.fromkeys(
        sysconfig.get_path(layout) for layout in ("include", "platinclude")
    )
    for header in python_headers:
        if header is None:
            raise ValueError("Python header location is unavailable")
        options.extend(("-isystem", header))
    if sys.platform == "darwin":
        sdk = subprocess.check_output(("xcrun", "--show-sdk-path"), text=True).strip()
        options.extend(("-isysroot", sdk))
    return options


def _portable_warnings(compiler: str, language: str = "c++") -> list[str]:
    supported: list[str] = []
    macros = subprocess.check_output(
        (compiler, "-dM", "-E", "-x", language, "-"), input=b""
    ).splitlines()
    defined = {line.split()[1] for line in macros if line.startswith(b"#define ")}
    specific: tuple[str, ...]
    if b"__clang__" in defined:
        specific = _CLANG_WARNINGS
    elif b"__GNUC__" in defined:
        specific = _GCC_WARNINGS
    else:
        raise ValueError(f"unsupported native quality compiler: {compiler}")
    requested = (*_COMMON_WARNINGS, *specific)
    check = (compiler, "-Werror", "-x", language, "-fsyntax-only", "-")
    probe_source = "int native_quality_probe(void);\n"
    if (
        subprocess.run(
            (*check, *requested), input=probe_source.encode(), capture_output=True
        ).returncode
        == 0
    ):
        return list(requested)
    for warning in requested:
        probe = subprocess.run(
            (*check, warning),
            input=probe_source,
            capture_output=True,
            text=True,
            check=False,
        )
        if probe.returncode == 0:
            supported.append(warning)
        else:
            print(f"{compiler}: unavailable in {language} mode: {warning}", flush=True)
    return supported


def _tracked_sources() -> tuple[list[Path], list[Path]]:
    output = subprocess.check_output(("git", "ls-files", "-z", "--cached"))
    paths = [Path(name.decode()) for name in output.split(b"\0") if name]
    units = sorted(path for path in paths if path.suffix in NATIVE_SOURCE_SUFFIXES)
    headers = sorted(path for path in paths if path.suffix in NATIVE_HEADER_SUFFIXES)
    if not units or not headers:
        raise ValueError("tracked C++ translation units and headers are required")
    return units, headers


def _unit_options(unit: Path, common: list[str]) -> list[str]:
    options = list(common)
    if unit.suffix == ".c":
        options = ["-std=c17" if flag == CXX_STANDARD else flag for flag in options]
        options.extend(("-x", "c"))
    if unit.parts[0] == "src":
        options.append("-DNDEBUG")
    if unit.parts[0] == "tests":
        options = [
            flag for flag in options if flag not in {"-fPIC", "-DPY_SSIZE_T_CLEAN"}
        ]
        if unit in (_SHARED_SWAR, _UNSIGNED_LIMBS):
            options.extend(("-I", str(_COMMON_HEADERS.resolve())))
        if unit != _UNSIGNED_LIMBS:
            options.extend(("-I", str(_REVERSE_HEADERS.resolve())))
    options.extend(f"-D{flag}" for flag in _PROBE_DEFINES.get(unit, ()))
    return options


def _verify_format_coverage(formatter: str, sources: list[Path]) -> None:
    ignored = subprocess.run(
        (formatter, "--list-ignored", *map(str, sources)),
        capture_output=True,
        text=True,
        check=True,
    )
    if ignored.stdout.strip():
        raise ValueError(
            f"clang-format ignored tracked inputs: {ignored.stdout.strip()}"
        )
    for source in sources:
        if _FORMAT_OFF.search(source.read_text(encoding="utf-8")):
            raise ValueError(f"clang-format is disabled in {source}")
        config = subprocess.run(
            (formatter, "--dump-config", f"--assume-filename={source}"),
            capture_output=True,
            text=True,
            check=True,
        )
        if not re.search(r"(?m)^DisableFormat:\s+false\s*$", config.stdout):
            raise ValueError(
                f"clang-format configuration disables or omits formatting for {source}"
            )


def _contexts(
    units: list[Path], common: list[str]
) -> list[tuple[Path, tuple[str, ...]]]:
    contexts = [(unit, tuple(_unit_options(unit, common))) for unit in units]
    rev10 = _REVERSE_HEADERS / "rev10.cpp"
    if rev10 in units:
        for probe in ("native_rev10_dispatch.cpp", "native_rev10_lowered_cap.cpp"):
            path = Path("tests/validation/reversal") / probe
            if path in units:
                contexts.append((rev10, tuple(_unit_options(path, common))))
    return contexts


def _header_owners(
    compiler: str,
    contexts: list[tuple[Path, tuple[str, ...]]],
    headers: list[Path],
) -> dict[Path, list[tuple[Path, tuple[str, ...]]]]:
    root = Path.cwd()
    known = {header.resolve(): header for header in headers}
    owners: dict[Path, list[tuple[Path, tuple[str, ...]]]] = {
        header: [] for header in headers
    }
    for unit, options in contexts:
        result = subprocess.check_output(
            (
                compiler,
                *options,
                "-MM",
                "-MT",
                "quality",
                str(unit),
            ),
            text=True,
        )
        _, separator, dependencies = result.partition(":")
        if not separator:
            raise ValueError(f"compiler did not report dependencies for {unit}")
        for name in shlex.split(dependencies.replace("\\\n", " ")):
            header = known.get((root / name).resolve())
            owner = (unit, options)
            if header is not None and owner not in owners[header]:
                owners[header].append(owner)
    missing = [str(header) for header, found in owners.items() if not found]
    if missing:
        raise ValueError(
            "C++ headers without an owning translation unit: " + ", ".join(missing)
        )
    return owners


def _write_compile_commands(
    contexts: list[tuple[Path, tuple[str, ...]]], compiler: str
) -> None:
    root = Path.cwd()
    commands = [
        {
            "directory": str(root),
            "file": str(unit.resolve()),
            "arguments": [
                compiler,
                *options,
                "-c",
                str(unit.resolve()),
            ],
        }
        for unit, options in contexts
    ]
    destination = root / "compile_commands.json"
    destination.write_text(json.dumps(commands, indent=2) + "\n")
    print(f"Wrote {len(commands)} C++ compile commands to {destination}", flush=True)


def _verify_include_cleaner(tidy: str, common: list[str], directory: Path) -> None:
    # A header filter alone does not make include-cleaner inspect headers.
    # Exercise the installed check on both kinds of main input.
    (directory / "unused.h").write_text(
        "#ifndef NC_UNUSED_CONTROL_H\n#define NC_UNUSED_CONTROL_H\n"
        "int unused_control(void);\n#endif\n"
    )
    c_common = ["-std=c17" if flag == CXX_STANDARD else flag for flag in common]
    for suffix, language, flags in (
        (".cpp", "c++", common),
        (".hpp", "c++-header", common),
        (".c", "c", c_common),
        (".h", "c-header", c_common),
    ):
        is_c = language in {"c", "c-header"}
        body = (
            '#include "unused.h"\nint count(const char *s) { return s != 0; }\n'
            if is_c
            else "#include <vector>\n#include <string>\n"
            "int count(const std::vector<int>& values) { return int(values.size()); }\n"
        )
        source = directory / ("include_cleaner_control" + suffix)
        source.write_text(body)
        result = subprocess.run(
            (
                tidy,
                f"--config-file={Path('.clang-tidy').resolve()}",
                "--warnings-as-errors=*",
                str(source),
                "--",
                *flags,
                "-x",
                language,
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        diagnostics = result.stdout + result.stderr
        unused = "unused.h" if is_c else "string"
        if (
            result.returncode == 0
            or "misc-include-cleaner" not in diagnostics
            or unused not in diagnostics
            or "not used directly" not in diagnostics
        ):
            raise ValueError(
                f"include-cleaner did not reject the unused include in {suffix}"
            )


def _python_header_overlay(
    directory: Path,
    *,
    darwin_sdk: Path | None = None,
    darwin_wrapper: Path | None = None,
) -> Path:
    """Describe supported public headers in clang-tidy's virtual SDK."""
    files: list[dict[str, str]] = []
    identity = hashlib.sha256()
    for layout in ("include", "platinclude"):
        include = sysconfig.get_path(layout)
        if include is None:
            raise ValueError("Python header location is unavailable")
        sdk = Path(include)
        if not (sdk / "Python.h").is_file():
            continue
        for name, exported_includes in (
            ("Python.h", _PYTHON_UMBRELLA_INCLUDE),
            ("pyport.h", _PYTHON_VISIBILITY_INCLUDE),
        ):
            header = sdk / name
            if not header.is_file() or any(
                item["name"] == str(header) for item in files
            ):
                continue
            source = header.read_text(encoding="utf-8")
            annotated, exported = exported_includes.subn(
                r"\1 // IWYU pragma: export", source
            )
            if not exported and name == "Python.h":
                raise ValueError(
                    f"cannot identify CPython umbrella exports in {header}"
                )
            if not exported:
                continue
            identity.update(str(header).encode() + b"\0" + annotated.encode() + b"\0")
            content = directory / f"python-umbrella-{layout}-{name}"
            content.write_text(annotated, encoding="utf-8")
            files.append(
                {"type": "file", "name": str(header), "external-contents": str(content)}
            )
    if not files:
        raise ValueError("Python.h is required for the native quality checks")
    if darwin_sdk is not None:
        header = darwin_sdk / "usr/include/stdlib.h"
        source = header.read_text(encoding="utf-8")
        annotated, exported = _DARWIN_STDLIB_INCLUDE.subn(
            r"\1 // IWYU pragma: export", source
        )
        if exported != 1:
            raise ValueError(f"cannot identify Darwin stdlib export in {header}")
        identity.update(str(header).encode() + b"\0" + annotated.encode() + b"\0")
        content = directory / "darwin-stdlib.h"
        content.write_text(annotated, encoding="utf-8")
        files.append(
            {"type": "file", "name": str(header), "external-contents": str(content)}
        )
        if darwin_wrapper is not None and darwin_wrapper != header:
            wrapper_source = darwin_wrapper.read_text(encoding="utf-8")
            wrapper, matches = _CXX_STDLIB_INCLUDE.subn(
                r"\1 // IWYU pragma: export", wrapper_source
            )
            if matches != 1:
                raise ValueError(
                    f"cannot identify C++ stdlib export in {darwin_wrapper}"
                )
            identity.update(
                str(darwin_wrapper).encode() + b"\0" + wrapper.encode() + b"\0"
            )
            content = directory / "darwin-cxx-stdlib.h"
            content.write_text(wrapper, encoding="utf-8")
            files.append(
                {
                    "type": "file",
                    "name": str(darwin_wrapper),
                    "external-contents": str(content),
                }
            )
    overlay = directory / f"python-umbrella-{identity.hexdigest()}.json"
    overlay.write_text(
        json.dumps({"version": 0, "use-external-names": False, "roots": files})
    )
    return overlay


def _darwin_stdlib_wrapper(clang: str, options: list[str]) -> Path:
    """Find the public C++ wrapper selected by this compiler and SDK."""
    result = subprocess.run(
        (clang, *options, "-E", "-H", "-x", "c++", "-"),
        input="#include <stdlib.h>\n",
        capture_output=True,
        text=True,
        check=True,
    )
    for line in result.stderr.splitlines():
        match = re.match(r"^\.\s+(.*?/stdlib\.h)$", line)
        if match:
            return Path(match.group(1))
    raise ValueError("compiler did not report the public stdlib.h include")


def _verify_darwin_stdlib_exports(
    tidy: str, options: list[str], directory: Path, overlay: Path
) -> None:
    """Check the public POSIX environment declarations and include ownership."""
    (directory / "transitive_stdlib.hpp").write_text("#include <stdlib.h>\n")
    use = (
        'int change_environment() { return setenv("NC_CONTROL", "1", 1) + '
        'unsetenv("NC_CONTROL"); }\n'
    )
    controls = (
        ("direct", "#include <stdlib.h>\n" + use, None),
        ("missing", '#include "transitive_stdlib.hpp"\n' + use, "no header providing"),
        (
            "unused",
            "#include <stdlib.h>\n#include <vector>\n" + use,
            "vector is not used directly",
        ),
    )
    for name, body, expected in controls:
        source = directory / f"{name}_darwin_stdlib.cpp"
        source.write_text(body)
        result = subprocess.run(
            (
                tidy,
                f"--vfsoverlay={overlay}",
                "--checks=-*,misc-include-cleaner",
                "--warnings-as-errors=*",
                str(source),
                "--",
                *options,
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        diagnostics = result.stdout + result.stderr
        if expected is None and result.returncode:
            raise ValueError(f"stdlib.h export positive control failed:\n{diagnostics}")
        if expected is not None and (
            not result.returncode
            or "misc-include-cleaner" not in diagnostics
            or expected not in diagnostics
        ):
            raise ValueError(f"stdlib.h {name} control failed:\n{diagnostics}")


def _verify_python_header_exports(
    tidy: str, options: list[str], directory: Path, overlay: Path
) -> None:
    """Keep direct Python includes subject to both Include Cleaner diagnostics."""
    (directory / "transitive_python.hpp").write_text("#include <Python.h>\n")
    use = (
        "PyObject *boxed(unsigned long long count) {\n"
        "    return PyLong_FromUnsignedLongLong(count);\n}\n"
    )
    controls = (
        (
            "direct",
            "#include <Python.h>\nPyMODINIT_FUNC PyInit_ownership_probe(void);\n" + use,
            None,
        ),
        ("missing", '#include "transitive_python.hpp"\n' + use, "no header providing"),
        (
            "unused",
            "#include <Python.h>\nint meaning() { return 42; }\n",
            "Python.h is not used directly",
        ),
    )
    for name, body, expected in controls:
        source = directory / f"{name}_python_umbrella.cpp"
        source.write_text(body)
        result = subprocess.run(
            (
                tidy,
                f"--vfsoverlay={overlay}",
                "--checks=-*,misc-include-cleaner",
                "--warnings-as-errors=*",
                str(source),
                "--",
                *options,
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        diagnostics = result.stdout + result.stderr
        if expected is None and result.returncode:
            raise ValueError(f"Python.h export positive control failed:\n{diagnostics}")
        if expected is not None and (
            not result.returncode
            or "misc-include-cleaner" not in diagnostics
            or expected not in diagnostics
        ):
            raise ValueError(f"Python.h {name} control failed:\n{diagnostics}")


def _verify_identifier_length(tidy: str, common: list[str], directory: Path) -> None:
    """Check all three identifier categories with the active configuration."""
    cases = {
        "negative": (
            "int calculate(int x) { int y = 0; "
            "for (int i = 0; i < x; ++i) { y += i; } return y; }\n"
        ),
        "positive": (
            "int calculate(int limit) { int total = 0; "
            "for (int index = 0; index < limit; ++index) "
            "{ total += index; } return total; }\n"
        ),
    }
    for name, body in cases.items():
        source = directory / ("identifier_control_" + name + ".cpp")
        source.write_text(body)
        result = subprocess.run(
            (
                tidy,
                f"--config-file={Path('.clang-tidy').resolve()}",
                "--checks=-*,readability-identifier-length",
                "--warnings-as-errors=*",
                str(source),
                "--",
                *common,
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        diagnostics = result.stdout + result.stderr
        if name == "positive":
            if result.returncode != 0:
                raise ValueError("identifier-length positive control failed")
        elif result.returncode == 0 or not all(
            expected in diagnostics
            for expected in (
                "parameter name 'x'",
                "variable name 'y'",
                "loop variable name 'i'",
            )
        ):
            raise ValueError("identifier-length mutation controls were not rejected")


def _quality_commands(
    clang: str,
    tidy: str,
    contexts: list[tuple[Path, tuple[str, ...]]],
    headers: list[Path],
    compilers: list[str],
    warnings: dict[str, list[str]],
    directory: Path,
    overlay: Path,
) -> list[tuple[str, tuple[str, ...]]]:
    owners = _header_owners(clang, contexts, headers)
    tidy_command = (tidy, f"--vfsoverlay={overlay}")
    commands: list[tuple[str, tuple[str, ...]]] = []
    for number, (unit, options) in enumerate(contexts):
        for compiler_number, compiler in enumerate(compilers):
            commands.append(
                (
                    f"compile-{number:04d}-{compiler_number}",
                    (
                        compiler,
                        *options,
                        *warnings[
                            compiler + "\0c" if unit.suffix == ".c" else compiler
                        ],
                        "-Werror",
                        "-O2",
                        "-c",
                        str(unit),
                        "-o",
                        str(directory / f"{number}-{compiler_number}.o"),
                    ),
                )
            )
        commands.append(
            (f"unit-{number:04d}", (*tidy_command, str(unit), "--", *options))
        )
    number = 0
    for header, sources in owners.items():
        checked: set[tuple[str, ...]] = set()
        for owner, options in sources:
            if options in checked:
                continue
            checked.add(options)
            commands.append(
                (
                    f"header-{number:04d}",
                    (
                        *tidy_command,
                        "--config-file=" + str(Path(".clang-tidy").resolve()),
                        str(header),
                        "--",
                        *options,
                        "-x",
                        "c-header" if owner.suffix == ".c" else "c++-header",
                    ),
                )
            )
            number += 1
    groups = (
        [item for item in commands if item[0].startswith(prefix)]
        for prefix in ("compile-", "unit-", "header-")
    )
    return [item for row in zip_longest(*groups) for item in row if item is not None]


def _execute_quality_commands(
    commands: list[tuple[str, tuple[str, ...]]],
    scratch: Path,
    shard_index: int = 0,
    shard_count: int = 1,
    formatter: str | None = None,
) -> bool:
    from dataclasses import asdict

    from devtools.checks.release_workers import Job, JobResult, WorkerPool, worker_limit

    directory = report_run().path / "native-quality-workers"
    directory.mkdir(parents=True, exist_ok=False)
    all_names = [name for name, _ in commands]
    if not all_names or len(set(all_names)) != len(all_names):
        raise ValueError("native quality commands must have unique names")
    normalized = []
    for name, command in commands:
        parts = [
            f"--vfsoverlay=<{Path(part.partition('=')[2]).name}>"
            if part.startswith("--vfsoverlay=")
            else part
            for part in command
        ]
        if "-o" in parts:
            parts[parts.index("-o") + 1] = "<object-output>"
        normalized.append((name, parts))
    fingerprint = hashlib.sha256(json.dumps(normalized).encode()).hexdigest()
    selected = [
        item for i, item in enumerate(commands) if i % shard_count == shard_index
    ]
    expected = [name for name, _ in selected]
    if not expected:
        raise ValueError("native quality shard is empty")
    (directory / "plan.json").write_text(json.dumps(normalized, indent=2) + "\n")
    tool_digests = {}
    if shard_count > 1:
        if formatter is None:
            raise ValueError("native quality shard requires its formatter")
        tools = {command[0] for _, command in commands} | {formatter}
        for tool in sorted(tools):
            resolved = shutil.which(tool)
            if resolved is None:
                raise ValueError(f"native quality tool is unavailable: {tool}")
            with Path(resolved).open("rb") as stream:
                tool_digests[tool] = hashlib.file_digest(stream, "sha256").hexdigest()
    (directory / "shard.json").write_text(
        json.dumps(
            {
                "index": shard_index,
                "count": shard_count,
                "plan_sha256": fingerprint,
                "jobs": expected,
                "tool_sha256": tool_digests,
                "formatter": formatter,
            },
            indent=2,
        )
        + "\n"
    )
    jobs = [
        Job(directory / name, command, dict(os.environ)) for name, command in selected
    ]
    completed: list[dict[str, object]] = []

    def record_result(result: JobResult) -> None:
        completed.append(asdict(result))
        temporary = directory / ".outcomes.json.tmp"
        temporary.write_text(json.dumps(completed, indent=2) + "\n")
        temporary.replace(directory / "outcomes.json")

    results = WorkerPool(scratch).run(jobs, worker_limit(4), on_result=record_result)
    if [result.name for result in results] != expected:
        raise ValueError("native quality coverage is incomplete")
    return all(result.returncode == 0 for result in results)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    compiler_options = parser.add_mutually_exclusive_group()
    compiler_options.add_argument("--llvm-bin", type=Path)
    compiler_options.add_argument(
        "--linux-compiler",
        help="Check a Linux C++ compiler with its supported warnings",
    )
    parser.add_argument(
        "--write-compilation-database",
        action="store_true",
        help="Write local C++ editor commands using the active Python headers",
    )
    parser.add_argument(
        "--format-only",
        action="store_true",
        help="Check formatting and coverage without compiling or running clang-tidy",
    )
    parser.add_argument("--shard-index", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--shard-count", type=int, help=argparse.SUPPRESS)
    options = parser.parse_args()
    if (options.shard_index is None) != (options.shard_count is None):
        parser.error("both native quality shard arguments are required")
    shard_index = options.shard_index if options.shard_index is not None else 0
    shard_count = options.shard_count if options.shard_count is not None else 1
    if not 1 <= shard_count <= 16 or not 0 <= shard_index < shard_count:
        parser.error("invalid native quality shard")
    if shard_count != 1 and (options.format_only or options.write_compilation_database):
        parser.error("native quality shards cannot select another mode")
    if shard_count != 1:
        print(
            f"Native quality shard {shard_index + 1}/{shard_count}; "
            "this is partial evidence until all shards are joined.",
            flush=True,
        )
    if options.format_only and options.write_compilation_database:
        parser.error("--format-only cannot write a compilation database")
    if options.linux_compiler and sys.platform != "linux":
        parser.error("--linux-compiler requires Linux")
    tools = options.llvm_bin
    clang = str(tools / "clang++") if tools else shutil.which("clang++")
    clang_format = (
        str(tools / "clang-format") if tools else shutil.which("clang-format")
    )
    clang_tidy = str(tools / "clang-tidy") if tools else shutil.which("clang-tidy")
    try:
        units, headers = _tracked_sources()
        if options.format_only:
            if not clang_format:
                raise ValueError("clang-format is required")
            _verify_format_coverage(clang_format, units + headers)
            return subprocess.run(
                (clang_format, "--dry-run", "--Werror", *map(str, units + headers)),
                check=False,
            ).returncode
        if not clang:
            raise ValueError("clang++ is required for C++ and clang-tidy checks")
        compile_options = _compile_options()
        contexts = _contexts(units, compile_options)
        if options.write_compilation_database:
            _write_compile_commands(contexts, clang)
            return 0
        if not clang_format or not clang_tidy:
            raise ValueError("clang-format and clang-tidy are required")
        _verify_format_coverage(clang_format, units + headers)
        formatting = subprocess.run(
            (clang_format, "--dry-run", "--Werror", *map(str, units + headers)),
            check=False,
        )
        compilers = [clang]
        if options.linux_compiler and options.linux_compiler != clang:
            compilers.append(options.linux_compiler)
        warnings = {compiler: _portable_warnings(compiler) for compiler in compilers}
        if any(unit.suffix == ".c" for unit in units):
            warnings.update(
                {
                    compiler + "\0c": _portable_warnings(compiler, "c")
                    for compiler in compilers
                }
            )
        subprocess.run((clang_tidy, "--verify-config"), check=True)
        passed = formatting.returncode == 0
        from devtools.checks.release_workers import worker_scratch

        with worker_scratch(Path.cwd()) as scratch:
            directory = Path(scratch)
            _verify_include_cleaner(clang_tidy, compile_options, directory)
            _verify_identifier_length(clang_tidy, compile_options, directory)
            darwin_sdk = (
                Path(compile_options[compile_options.index("-isysroot") + 1])
                if sys.platform == "darwin"
                else None
            )
            wrapper = (
                _darwin_stdlib_wrapper(clang, compile_options)
                if darwin_sdk is not None
                else None
            )
            overlay = _python_header_overlay(
                directory, darwin_sdk=darwin_sdk, darwin_wrapper=wrapper
            )
            _verify_python_header_exports(
                clang_tidy, compile_options, directory, overlay
            )
            if darwin_sdk is not None:
                _verify_darwin_stdlib_exports(
                    clang_tidy, compile_options, directory, overlay
                )
            commands = _quality_commands(
                clang,
                clang_tidy,
                contexts,
                headers,
                compilers,
                warnings,
                directory,
                overlay,
            )
            passed = (
                _execute_quality_commands(
                    commands, directory, shard_index, shard_count, clang_format
                )
                and passed
            )
        return 0 if passed else 1
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Native kernel quality checks failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

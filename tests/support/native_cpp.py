"""Compile and run a bounded native test control."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any, cast

import pytest

from number_compiler.kernels._native_build import CXX_STANDARD


def require_clangxx() -> str:
    """Find Clang for tests that inspect its typed AST."""
    compiler = shutil.which("clang++")
    if compiler is None:
        pytest.skip("Clang is required for the source import pilot")
    return compiler


def _clang_stream(
    filter_name: str,
    *,
    source: str,
    source_text: str | None = None,
    cwd: Path | None = None,
    timeout: int = 20,
) -> bytes:
    """Inspect a file or stdin using Clang's typed JSON AST."""
    if (source == "-") != (source_text is not None):
        raise ValueError("stdin requires source text and file input does not")
    command = [require_clangxx()]
    if source_text is not None:
        command.extend(("-x", "c++"))
    command.extend(
        (
            CXX_STANDARD,
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            f"-ast-dump-filter={filter_name}",
            source,
        )
    )
    result = subprocess.run(
        command,
        input=source_text.encode() if source_text is not None else None,
        cwd=cwd,
        check=True,
        capture_output=True,
        timeout=timeout,
    )
    return result.stdout


def clang_ast(
    filter_name: str,
    *,
    source: str,
    source_text: str | None = None,
    cwd: Path | None = None,
    timeout: int = 20,
) -> dict[str, Any]:
    """Inspect a file or stdin using Clang's typed JSON AST."""
    stream = _clang_stream(
        filter_name, source=source, source_text=source_text, cwd=cwd, timeout=timeout
    )
    parsed: object = json.loads(stream)
    if not isinstance(parsed, dict):
        raise ValueError("Clang returned a non-object AST")
    parsed_dict = cast(dict[object, Any], parsed)
    if not all(isinstance(key, str) for key in parsed_dict):
        raise ValueError("Clang returned an invalid AST object")
    return cast(dict[str, Any], parsed_dict)


def compile_cpp(
    source: Path,
    executable: Path,
    *,
    compiler: str,
    flags: tuple[str, ...],
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 60,
) -> None:
    """Compile an oracle using its caller's explicit compiler and QA overlay."""
    subprocess.run(
        [compiler, CXX_STANDARD, *flags, str(source), "-o", str(executable)],
        cwd=cwd,
        env=env,
        check=True,
        timeout=timeout,
    )


def run_cpp_control(
    source: Path,
    executable: Path,
    *,
    input_text: str | None = None,
    includes: tuple[Path, ...] = (),
    defines: tuple[str, ...] = (),
    linked_sources: tuple[Path, ...] = (),
) -> str:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    subprocess.run(
        [
            compiler,
            CXX_STANDARD,
            "-O2",
            *(f"-D{define}" for define in defines),
            *(option for directory in includes for option in ("-I", str(directory))),
            str(source),
            *(str(linked) for linked in linked_sources),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return subprocess.run(
        [str(executable)],
        input=input_text,
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    ).stdout


def xor_source_constructors(cwd: Path, source: str) -> dict[str, dict[str, Any]]:
    """Read both exact constructor overloads from a real concatenated Clang stream."""
    from devtools.clang_carry_compiler import select_xor_declaration

    stream = _clang_stream("xor_rational_query::Source::Source", source=source, cwd=cwd)
    return {
        name: select_xor_declaration(
            stream, "CXXConstructorDecl", "Source", signature=signature
        )
        for name, signature in (
            ("rational_ctor", "void (unsigned int, unsigned int, unsigned int)"),
            (
                "root_ctor",
                "void (unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *)",
            ),
        )
    }


def xor_entry_capture(
    root: Path, source: str
) -> tuple[bytes, dict[str, dict[str, Any]]]:
    """Share actual source overloads, range constants and whole-digit storage."""
    from devtools.clang_carry_compiler import select_xor_declaration

    raw = _clang_stream("xor_rational_query::issue", source=source, cwd=root)
    entry = {
        name: select_xor_declaration(raw, "FunctionDecl", name)
        for name in ("issue", "issue_root")
    }
    for name in ("max_band", "max_whole", "max_lower"):
        entry[name] = clang_ast(f"xor_rational_query::{name}", source=source, cwd=root)
    entry["set_whole"] = clang_ast(
        "xor_rational_query::Source::set_whole", source=source, cwd=root
    )
    entry.update(xor_source_constructors(root, source))
    return raw, entry

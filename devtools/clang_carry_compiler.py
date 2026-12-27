#!/usr/bin/env python3
"""Capture the production C++ compile context without changing its arguments.

Set CXX to this executable, NC_CAPTURE_CXX to the absolute real compiler,
and NC_CAPTURE_DIR to an existing private directory. Only the reflected
engine and XOR binding compilations are recorded. Capture failure fails the compilation.
"""

import hashlib
import json
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, cast


def run(command: list[str]) -> bytes:
    return subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout


def inspection_args(args: list[str]) -> list[str]:
    result: list[str] = []
    skip = False
    for arg in args:
        if skip:
            skip = False
        elif arg in ("-o", "-MF", "-MT", "-MQ", "-MJ"):
            skip = True
        elif arg in ("-c", "-MD", "-MMD", "-MP"):
            continue
        elif arg.startswith("@"):
            raise ValueError("response files are not supported by this capture")
        else:
            result.append(arg)
    if skip:
        raise ValueError("missing compiler option argument")
    return result


def snapshot(compiler: Path, inspect: list[str]) -> tuple[list[dict[str, str]], bytes]:
    dependencies = run([str(compiler), *inspect, "-M", "-MT", "capture"])
    text = dependencies.decode("utf-8").replace("\\\n", " ")
    prefix, separator, names = text.partition(":")
    if prefix != "capture" or not separator:
        raise ValueError("unexpected compiler dependency output")
    files: list[dict[str, str]] = []
    for name in shlex.split(names):
        path = Path(name).resolve(strict=True)
        files.append(
            {"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        )
    macros = run([str(compiler), *inspect, "-dM", "-E"])
    return files, macros


def output_path(args: list[str]) -> Path:
    """Accept only the unambiguous compiler output spelling used by the build."""
    if args.count("-o") != 1:
        raise ValueError("expected exactly one compiler output")
    index = args.index("-o")
    if index + 1 >= len(args) or args[index + 1].startswith("-"):
        raise ValueError("missing compiler output")
    return Path(args[index + 1]).resolve(strict=False)


def write_record(directory: Path, kind: str, record: dict[str, object]) -> None:
    fd, filename = tempfile.mkstemp(
        prefix=f"clang-carry-{kind}-", suffix=".json", dir=directory
    )
    with os.fdopen(fd, "w", encoding="utf-8") as output:
        json.dump(record, output, sort_keys=True)
        output.write("\n")
    print(f"clang carry {kind} capture: {filename}", file=sys.stderr)


def link(compiler: Path, directory: Path, args: list[str], obj: Path) -> int:
    if any(arg.startswith("@") for arg in args):
        raise ValueError("link response files are not supported")
    output = output_path(args)
    binding_objects = (
        [
            Path(arg).resolve(strict=True)
            for arg in args
            if Path(arg).name == "bindings.o"
        ]
        if os.environ.get("NC_CAPTURE_XOR") == "1"
        else []
    )
    if len(binding_objects) > 1:
        raise ValueError("ambiguous XOR binding object")
    binding_before = (
        hashlib.sha256(binding_objects[0].read_bytes()).hexdigest()
        if binding_objects
        else None
    )
    binding_argv_digest = None
    if binding_objects:
        captures = list(directory.glob("clang-carry-xor-compile-*.json"))
        if len(captures) != 1:
            raise ValueError("missing or duplicate XOR compile capture")
        capture = json.loads(captures[0].read_text())
        if (
            capture.get("invocation_nonce") != os.environ.get("NC_CAPTURE_NONCE")
            or capture.get("object") != str(binding_objects[0])
            or capture.get("object_sha256") != binding_before
            or not isinstance(capture.get("argv"), list)
        ):
            raise ValueError("XOR compile capture does not match link")
        binding_argv_digest = hashlib.sha256(
            json.dumps(capture["argv"], separators=(",", ":")).encode()
        ).hexdigest()
    before = hashlib.sha256(obj.read_bytes()).hexdigest()
    completed = subprocess.run([str(compiler), *args], check=False)
    if completed.returncode:
        return completed.returncode
    after = hashlib.sha256(obj.read_bytes()).hexdigest()
    if before != after:
        raise ValueError("shared object changed during linking")
    if (
        binding_objects
        and hashlib.sha256(binding_objects[0].read_bytes()).hexdigest()
        != binding_before
    ):
        raise ValueError("XOR binding object changed during linking")
    write_record(
        directory,
        "link",
        {
            "schema": 1,
            "invocation_nonce": os.environ.get("NC_CAPTURE_NONCE"),
            "argv": [str(compiler), *args],
            "cwd": os.getcwd(),
            "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
            "object": str(obj),
            "object_sha256": after,
            "xor_binding_object": str(binding_objects[0]) if binding_objects else None,
            "xor_binding_object_sha256": binding_before,
            "xor_compile_argv_sha256": binding_argv_digest,
            "output": str(output),
            "output_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
        },
    )
    return 0


def select_xor_declaration(
    data: bytes, kind: str, name: str, *, signature: str | None = None
) -> dict[str, Any]:
    """Select exactly one matching declaration from concatenated Clang JSON."""
    text = data.decode("utf-8")
    decoder = json.JSONDecoder()
    position = 0
    matches: list[dict[str, Any]] = []
    while position < len(text):
        while position < len(text) and text[position].isspace():
            position += 1
        if position == len(text):
            break
        value, position = decoder.raw_decode(text, position)
        if isinstance(value, dict):
            fields = cast(dict[str, Any], value)
            if (
                fields.get("kind") == kind
                and fields.get("name") == name
                and (
                    signature is None
                    or fields.get("type", {}).get("qualType") == signature
                )
            ):
                matches.append(fields)
    if len(matches) != 1:
        raise ValueError(f"expected one {kind} declaration {name}")
    return matches[0]


def select_xor_namespace(data: bytes) -> dict[str, Any]:
    """Select the unique octal word namespace."""
    try:
        return select_xor_declaration(data, "NamespaceDecl", "octal_word")
    except ValueError as exc:
        raise ValueError("expected one octal word namespace") from exc


def capture_xor_binding(compiler: Path, directory: Path, args: list[str]) -> int:
    """Capture the inline XOR row from the actual production binding compile."""
    inspect = inspection_args(args)
    before = snapshot(compiler, inspect)

    def dump(selector: str) -> bytes:
        return run(
            [
                str(compiler),
                *inspect,
                "-fsyntax-only",
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                f"-ast-dump-filter={selector}",
            ]
        )

    ast = dump("octal_word::one_row")
    tree = json.loads(ast)
    if tree.get("kind") != "FunctionDecl" or tree.get("name") != "one_row":
        raise ValueError("expected exactly one selected octal row")
    caller_ast = dump("octal_word")
    caller = select_xor_namespace(caller_ast)
    seam = {}
    for name, selector in (
        ("issue", "xor_rational_query::issue_source"),
        ("band", "xor_rational_query::Source::band"),
    ):
        raw = dump(selector)
        seam[name] = json.loads(raw)
    entry = {}
    for name, selector, kind in (
        ("issue", "xor_rational_query::issue", "FunctionDecl"),
        ("issue_root", "xor_rational_query::issue_root", "FunctionDecl"),
        ("set_whole", "xor_rational_query::Source::set_whole", "CXXMethodDecl"),
        *(
            (name, f"xor_rational_query::{name}", "VarDecl")
            for name in ("max_band", "max_whole", "max_lower")
        ),
    ):
        raw = dump(selector)
        entry[name] = select_xor_declaration(raw, kind, name)
    constructors = dump("xor_rational_query::Source::Source")
    for name, signature in (
        ("rational_ctor", "void (unsigned int, unsigned int, unsigned int)"),
        (
            "root_ctor",
            "void (unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *)",
        ),
    ):
        entry[name] = select_xor_declaration(
            constructors, "CXXConstructorDecl", "Source", signature=signature
        )
    completed = subprocess.run([str(compiler), *args], check=False)
    if completed.returncode:
        return completed.returncode
    files, macros = snapshot(compiler, inspect)
    if before != (files, macros):
        raise ValueError("XOR compiler inputs changed during compilation")
    obj = output_path(args)
    write_record(
        directory,
        "xor-compile",
        {
            "schema": 1,
            "invocation_nonce": os.environ.get("NC_CAPTURE_NONCE"),
            "cwd": os.getcwd(),
            "argv": [str(compiler), *args],
            "environment": {
                name: os.environ.get(name)
                for name in (
                    "SDKROOT",
                    "MACOSX_DEPLOYMENT_TARGET",
                    "DEVELOPER_DIR",
                    "CPATH",
                    "CPLUS_INCLUDE_PATH",
                    "COMPILER_PATH",
                    "ARCHFLAGS",
                )
            },
            "compiler": str(compiler.resolve(strict=True)),
            "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
            "version": run([str(compiler), "--version"]).decode("utf-8"),
            "target": run([str(compiler), "-dumpmachine"]).decode("utf-8").strip(),
            "predefined_macros": macros.decode("utf-8"),
            "xor_one_row_ast": tree,
            "xor_caller_ast": caller,
            "xor_seam_ast": seam,
            "xor_entry_ast": entry,
            "dependencies": files,
            "object": str(obj),
            "object_sha256": hashlib.sha256(obj.read_bytes()).hexdigest(),
        },
    )
    return 0


def main() -> int:
    compiler = Path(os.environ["NC_CAPTURE_CXX"])
    directory = Path(os.environ["NC_CAPTURE_DIR"])
    if (
        not compiler.is_absolute()
        or not directory.is_absolute()
        or not directory.is_dir()
    ):
        raise ValueError("capture compiler and existing directory must be absolute")
    args = sys.argv[1:]
    if os.environ.get("NC_CAPTURE_XOR") == "1" and any(
        Path(arg).name == "bindings.cpp" for arg in args
    ):
        return capture_xor_binding(compiler, directory, args)
    if not any(Path(arg).name == "reflected_multiply_engine.cpp" for arg in args):
        objects = [
            Path(arg).resolve(strict=False)
            for arg in args
            if Path(arg).name == "reflected_multiply_engine.o"
        ]
        if objects:
            if len(objects) != 1 or "-c" in args:
                raise ValueError("unexpected shared-object link invocation")
            return link(compiler, directory, args, objects[0])
        return subprocess.run([str(compiler), *args], check=False).returncode
    inspect = inspection_args(args)
    before = snapshot(compiler, inspect)
    ast = run(
        [
            str(compiler),
            *inspect,
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=relative_cell",
        ]
    )
    tree = json.loads(ast)
    if tree.get("kind") != "FunctionDecl" or tree.get("name") != "relative_cell":
        raise ValueError("expected exactly one relative_cell declaration")
    caller_ast = run(
        [
            str(compiler),
            *inspect,
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=dense_wave",
        ]
    )
    caller = json.loads(caller_ast)
    if caller.get("kind") != "FunctionDecl" or caller.get("name") != "dense_wave":
        raise ValueError("expected exactly one dense_wave declaration")
    completed = subprocess.run([str(compiler), *args], check=False)
    if completed.returncode:
        return completed.returncode
    files, macros = snapshot(compiler, inspect)
    if before != (files, macros):
        raise ValueError("compiler inputs changed during compilation")
    obj = output_path(args)
    record: dict[str, object] = {
        "schema": 1,
        "invocation_nonce": os.environ.get("NC_CAPTURE_NONCE"),
        "cwd": os.getcwd(),
        "argv": [str(compiler), *args],
        "environment": {
            name: os.environ.get(name)
            for name in (
                "SDKROOT",
                "MACOSX_DEPLOYMENT_TARGET",
                "DEVELOPER_DIR",
                "CPATH",
                "CPLUS_INCLUDE_PATH",
                "COMPILER_PATH",
                "ARCHFLAGS",
            )
        },
        "compiler": str(compiler.resolve(strict=True)),
        "compiler_sha256": hashlib.sha256(compiler.read_bytes()).hexdigest(),
        "version": run([str(compiler), "--version"]).decode("utf-8"),
        "target": run([str(compiler), "-dumpmachine"]).decode("utf-8").strip(),
        "predefined_macros": macros.decode("utf-8"),
        "relative_cell_ast": tree,
        "dense_wave_ast": caller,
        "dependencies": files,
        "object": str(obj),
        "object_sha256": hashlib.sha256(obj.read_bytes()).hexdigest(),
    }
    write_record(directory, "compile", record)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

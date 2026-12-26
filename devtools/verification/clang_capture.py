#!/usr/bin/env python3
"""Capture the production C++ compile context without changing its arguments.

Set CXX to this executable, NC_CAPTURE_CXX to the absolute real compiler,
and NC_CAPTURE_DIR to an existing private directory. Only the reflected
engine compilation is recorded. Capture failure fails the compilation.
"""

import hashlib
import json
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path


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
    if not any(Path(arg).name == "reflected_multiply_engine.cpp" for arg in args):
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
    completed = subprocess.run([str(compiler), *args], check=False)
    if completed.returncode:
        return completed.returncode
    files, macros = snapshot(compiler, inspect)
    if before != (files, macros):
        raise ValueError("compiler inputs changed during compilation")
    record = {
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
        "dependencies": files,
    }
    fd, filename = tempfile.mkstemp(
        prefix="clang-carry-", suffix=".json", dir=directory
    )
    with os.fdopen(fd, "w", encoding="utf-8") as output:
        json.dump(record, output, sort_keys=True)
        output.write("\n")
    print(f"clang carry capture: {filename}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

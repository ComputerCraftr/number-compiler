#!/usr/bin/env python3
"""Capture the production C++ compile context without changing its arguments.

Set CXX to this executable, NC_CAPTURE_CXX to the absolute real compiler,
NC_CAPTURE_SOURCE_ROOT to the exact Git source root, and NC_CAPTURE_DIR to
an existing private directory. Only the reflected engine and XOR binding
compilations are recorded. Capture failure fails the compilation.
"""

import hashlib
import json
import os
import shlex
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path
from typing import Any, cast


def run(command: list[str]) -> bytes:
    return subprocess.run(
        command, check=True, stdout=subprocess.PIPE, timeout=30
    ).stdout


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


_CAPTURED_IO_FUNCTIONS = frozenset(
    {
        "open",
        "openat",
        "fopen",
        "freopen",
        "fdopen",
        "fread",
        "fgetc",
        "fgets",
        "fscanf",
        "pread",
        "preadv",
        "read",
        "readv",
        "mmap",
        "open64",
        "openat64",
        "fopen64",
        "stat",
        "lstat",
        "fstatat",
        "readlink",
        "opendir",
        "readdir",
        "socket",
        "socketpair",
        "connect",
        "accept",
        "accept4",
        "recv",
        "recvfrom",
        "recvmsg",
        "send",
        "sendto",
        "sendmsg",
        "system",
        "popen",
        "fork",
        "execve",
        "execv",
        "execl",
        "posix_spawn",
        "syscall",
        "dlopen",
        "dlsym",
    }
)
_CAPTURED_STREAM_TYPES = (
    "basic_ifstream",
    "basic_fstream",
    "basic_filebuf",
    "std::ifstream",
    "std::fstream",
    "std::filebuf",
    "std::wifstream",
    "std::wfstream",
    "std::wfilebuf",
)


def native_toolchain_roots(compiler: Path) -> tuple[Path, ...]:
    """Derive trusted include roots from Clang and this interpreter, not -I."""
    raw = run([str(compiler), "-print-resource-dir"]).decode("utf-8").strip()
    resource = Path(raw).resolve(strict=True)
    if not Path(raw).is_absolute() or not resource.is_dir():
        raise ValueError("invalid Clang resource directory")
    roots = {resource}
    for path in (Path("/usr/include"), Path("/usr/lib/gcc")):
        if path.is_dir():
            roots.add(path.resolve(strict=True))
    for name in ("include", "platinclude"):
        raw_include = sysconfig.get_path(name)
        if raw_include and Path(raw_include).is_dir():
            roots.add(Path(raw_include).resolve(strict=True))
    # Apple SDK and libc++ headers belong to the same developer installation
    # as the authenticated Clang resource directory.
    for path in resource.parents:
        if path.name == "Developer" and path.parent.name == "Contents":
            roots.add(path)
            break
        if path.name == "CommandLineTools" and path.parent.name == "Developer":
            roots.add(path)
            break
    return tuple(sorted(roots))


def check_captured_native_inputs(
    fragments: tuple[dict[str, Any], ...],
    dependencies: list[dict[str, str]],
    project_root: Path,
    trusted_system_roots: tuple[Path, ...],
    *,
    max_nodes: int = 100_000,
    allow_retired_project: bool = False,
) -> int:
    """Check captured AST fragments and Clang dependency provenance only.

    This detects listed direct file/network/process references and foreign
    includes in the captured compile. It does not certify uncaptured
    functions, indirect calls, compiler correctness or system headers.
    """
    if type(max_nodes) is not int or max_nodes < 1:
        raise ValueError("invalid native input policy budget")
    if len(dependencies) > 8192:
        raise ValueError("native input policy dependency budget exceeded")
    if type(allow_retired_project) is not bool:
        raise TypeError("native input policy retirement flag must be Boolean")
    project = project_root.resolve(strict=not allow_retired_project)
    if (
        not project_root.is_absolute()
        or project == Path("/")
        or (not allow_retired_project and not project.is_dir())
    ):
        raise ValueError("invalid native input policy project root")
    roots = tuple(root.resolve(strict=True) for root in trusted_system_roots)
    if any(not root.is_dir() or root == Path("/") for root in roots):
        raise ValueError("invalid native input policy trusted root")
    for item in dependencies:
        raw = Path(item["path"])
        if not raw.is_absolute():
            raise ValueError("relative native dependency")
        path = raw.resolve(strict=False)
        if path.is_relative_to(project):
            # The portable join checks retired staging inputs against exact
            # Git blobs. A live capture must still read every local file.
            if not allow_retired_project and not path.is_file():
                raise ValueError(f"missing native project dependency: {raw}")
        elif not path.is_file() or not any(path.is_relative_to(root) for root in roots):
            raise ValueError(f"native dependency outside trusted roots: {raw}")
    pending: list[object] = list(fragments)
    visited = 0
    while pending:
        node = pending.pop()
        visited += 1
        if visited > max_nodes:
            raise ValueError("native input policy AST budget exceeded")
        if isinstance(node, dict):
            fields = cast(dict[str, Any], node)
            kind = fields.get("kind")
            if kind in {"GCCAsmStmt", "MSAsmStmt"}:
                raise ValueError("unsupported native inline assembly in captured AST")
            if kind == "DeclRefExpr":
                target = cast(dict[str, object] | None, fields.get("referencedDecl"))
                if (
                    isinstance(target, dict)
                    and target.get("kind") == "FunctionDecl"
                    and target.get("name") in _CAPTURED_IO_FUNCTIONS
                ):
                    raise ValueError(
                        f"native external input/output reference: {target['name']}"
                    )
            typ = cast(dict[str, object] | None, fields.get("type"))
            if isinstance(typ, dict) and any(
                marker in str(typ.get(key, ""))
                for marker in _CAPTURED_STREAM_TYPES
                for key in ("qualType", "desugaredQualType")
            ):
                raise ValueError("native file stream in captured AST")
            pending.extend(
                fields[key] for key in fields if isinstance(fields[key], (dict, list))
            )
        elif isinstance(node, list):
            pending.extend(cast(list[object], node))
    return visited


def require_tracked_capture_sources(
    project: Path, source: Path, dependencies: list[dict[str, str]]
) -> None:
    """Require local preprocessor inputs in the actual Git source index."""
    top = Path(
        run(["git", "-C", str(source), "rev-parse", "--show-toplevel"]).decode().strip()
    ).resolve(strict=True)
    if top != source:
        raise ValueError("native capture source is not a Git root")
    local = {
        Path(item["path"]).relative_to(project).as_posix()
        for item in dependencies
        if Path(item["path"]).is_relative_to(project)
    }
    if not local:
        raise ValueError("native capture has no local source dependency")
    raw = run(["git", "-C", str(source), "ls-files", "-z", "--", *sorted(local)])
    tracked = {os.fsdecode(item) for item in raw.split(b"\0") if item}
    if tracked != local:
        raise ValueError("native capture includes untracked project input")
    total_bytes = 0
    for relative in local:
        source_file = (source / relative).resolve(strict=True)
        if not source_file.is_relative_to(source) or not source_file.is_file():
            raise ValueError("native capture source input escapes its Git root")
        size = source_file.stat().st_size
        total_bytes += size
        if size > 16 * 1024**2 or total_bytes > 256 * 1024**2:
            raise ValueError("native capture source byte budget exceeded")
        if (
            hashlib.sha256(source_file.read_bytes()).digest()
            != hashlib.sha256((project / relative).read_bytes()).digest()
        ):
            raise ValueError("native capture staging differs from its Git source")


def capture_input_policy(
    compiler: Path,
    fragments: tuple[dict[str, Any], ...],
    dependencies: list[dict[str, str]],
) -> dict[str, object]:
    """Apply the bounded policy to the actual capture before compilation."""
    roots = native_toolchain_roots(compiler)
    project = Path.cwd().resolve(strict=True)
    raw_source = Path(os.environ["NC_CAPTURE_SOURCE_ROOT"])
    if not raw_source.is_absolute():
        raise ValueError("native capture source root must be absolute")
    source = raw_source.resolve(strict=True)
    count = check_captured_native_inputs(fragments, dependencies, project, roots)
    require_tracked_capture_sources(project, source, dependencies)
    return {
        "scope": "captured-ast-direct-io-and-preprocessor-dependencies",
        "nodes": count,
        "source_root": str(source),
        "trusted_system_roots": [str(root) for root in roots],
    }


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


def select_xor_query_namespace(
    data: bytes,
) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """Select entry authority from one Clang namespace capture, preserving IDs."""
    namespace = select_xor_declaration(data, "NamespaceDecl", "xor_rational_query")

    def pick(
        nodes: list[dict[str, Any]], kind: str, name: str, signature: str | None = None
    ) -> dict[str, Any]:
        matches = [
            node
            for node in nodes
            if node.get("kind") == kind
            and node.get("name") == name
            and (signature is None or node.get("type", {}).get("qualType") == signature)
        ]
        if len(matches) != 1:
            raise ValueError(f"expected one {kind} declaration {name}")
        return matches[0]

    namespace_loc = namespace.get("loc")
    namespace_range = namespace.get("range")
    if not isinstance(namespace_loc, dict) or not isinstance(namespace_range, dict):
        raise ValueError("missing XOR namespace location")
    namespace_loc = cast(dict[str, Any], namespace_loc)
    namespace_range = cast(dict[str, Any], namespace_range)
    source_file = namespace_loc.get("file")
    begin = namespace_range.get("begin", {}).get("offset")
    end = namespace_range.get("end", {}).get("offset")
    if (
        not isinstance(source_file, str)
        or not source_file
        or not isinstance(begin, int)
        or not isinstance(end, int)
        or begin > end
    ):
        raise ValueError("invalid XOR namespace source range")

    def inherit_location(node: dict[str, Any]) -> None:
        loc = node.get("loc")
        span = node.get("range")
        if not isinstance(loc, dict) or not isinstance(span, dict):
            raise ValueError("missing XOR declaration source location")
        loc = cast(dict[str, Any], loc)
        span = cast(dict[str, Any], span)
        offset = loc.get("offset")
        start = span.get("begin", {}).get("offset")
        stop = span.get("end", {}).get("offset")
        if (
            not all(isinstance(value, int) for value in (offset, start, stop))
            or not (begin <= start <= offset <= stop <= end)
            or loc.get("file", source_file) != source_file
            or span.get("begin", {}).get("file", source_file) != source_file
            or span.get("end", {}).get("file", source_file) != source_file
        ):
            raise ValueError("XOR declaration outside namespace source range")
        node["loc"] = {**loc, "file": source_file}

    def declarations(parent: dict[str, Any]) -> list[dict[str, Any]]:
        nodes: object = parent.get("inner")
        if not isinstance(nodes, list):
            raise ValueError("missing XOR declaration children")
        return [
            cast(dict[str, Any], node)
            for node in cast(list[object], nodes)
            if isinstance(node, dict)
        ]

    children = declarations(namespace)
    source = pick(children, "CXXRecordDecl", "Source")
    methods = declarations(source)
    result = {
        name: pick(children, "VarDecl", name)
        for name in (
            "max_band",
            "max_whole",
            "max_lower",
            "octal_radix",
            "max_rational_numerator",
            "max_small_radicand",
            "max_root_whole",
            "selected_word_digits",
        )
    }
    result.update(
        {
            name: pick(children, "CXXRecordDecl", name)
            for name in ("RationalInput", "RootInput", "SourceQuery")
        }
    )
    result.update(
        {
            name: pick(children, "FunctionDecl", name)
            for name in ("issue", "issue_root", "issue_source")
        }
    )
    result["set_whole"] = pick(methods, "CXXMethodDecl", "set_whole")
    for key, sig in (
        ("rational_ctor", "void (RationalInput)"),
        ("root_ctor", "void (RootInput)"),
    ):
        result[key] = pick(methods, "CXXConstructorDecl", "Source", sig)
    for node in result.values():
        inherit_location(node)
    seam = {
        "issue": result["issue_source"],
        "query_type": result["SourceQuery"],
        "band_type": pick(children, "CXXRecordDecl", "BandRequest"),
        "multiplier_field": pick(methods, "FieldDecl", "multiplier_"),
        "read_state": pick(methods, "CXXRecordDecl", "ReadState"),
        "projection": pick(children, "VarDecl", "max_projection_digits"),
        "band": pick(methods, "CXXMethodDecl", "band"),
        "resolve": pick(methods, "CXXMethodDecl", "resolve_inlet"),
        "selected": pick(methods, "CXXMethodDecl", "select_output"),
        "populate": pick(methods, "CXXMethodDecl", "populate_faces"),
    }
    for node in seam.values():
        inherit_location(node)
    return result, seam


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
    entry, seam = select_xor_query_namespace(dump("xor_rational_query"))
    policy = capture_input_policy(
        compiler, (tree, caller, *seam.values(), *entry.values()), before[0]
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
            "input_policy": policy,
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
    policy = capture_input_policy(compiler, (tree, caller), before[0])
    completed = subprocess.run([str(compiler), *args], check=False)
    if completed.returncode:
        return completed.returncode
    files, macros = snapshot(compiler, inspect)
    if before != (files, macros):
        raise ValueError("compiler inputs changed during compilation")
    obj = output_path(args)
    record: dict[str, object] = {
        "schema": 1,
        "input_policy": policy,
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

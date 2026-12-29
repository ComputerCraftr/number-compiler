"""Bind the XOR row capture to its production object and installed wheel.

The wrapper, compiler and package process are trusted capture components. This
checks their identities and artifacts; it is not a compiler-correctness proof.
"""

import copy
import json
import re
import subprocess
from pathlib import Path
from typing import Any, cast

from devtools.checks.durable_receipts import contains_volatile_reference
from devtools.checks.installed_distribution import wheel_package_bytes
from devtools.verification.clang_carry_join import digest_bytes, git_source_bytes
from devtools.verification.clang_carry_link import abi_options
from devtools.verification.clang_xor_caller_ast import verify_xor_caller_ast
from devtools.verification.clang_xor_entry import verify_xor_entry_capture
from devtools.verification.clang_xor_seam import verify_xor_seam
from devtools.verification.clang_xor_word_ast import (
    elaborate_octal_one_row,
    verify_octal_bit_width_qualification,
)
from number_compiler.kernels._native_build import CXX_STANDARD

XOR_SOURCE = "src/number_compiler/kernels/native_reverse/bindings.cpp"
XOR_HEADER = "src/number_compiler/kernels/native_reverse/octal_word_action.hpp"
XOR_QUERY = "src/number_compiler/kernels/native_reverse/xor_rational_query.hpp"


def normalize_xor_source_locations(tree: dict[str, Any], root: Path) -> dict[str, Any]:
    """Project captured source paths without reading the retired build tree."""
    result = copy.deepcopy(tree)
    pending: list[object] = [result]
    visited = 0
    while pending:
        current = pending.pop()
        visited += 1
        if visited > 16384:
            raise ValueError("XOR AST location budget exceeded")
        if isinstance(current, dict):
            entries = cast(dict[str, Any], current)
            for key, value in entries.items():
                if (
                    key == "file"
                    and isinstance(value, str)
                    and Path(value).is_absolute()
                ):
                    try:
                        entries[key] = (
                            Path(value)
                            .resolve(strict=False)
                            .relative_to(root)
                            .as_posix()
                        )
                    except ValueError:
                        pass
                elif isinstance(value, (dict, list)):
                    pending.append(cast(object, value))
        elif isinstance(current, list):
            pending.extend(cast(list[object], current))
    return result


def verify_xor_binding_capture(
    record: dict[str, Any],
    links: list[dict[str, Any]],
    repo: Path,
    commit: str,
    nonce: str,
    wheel: Path,
    compiler_digest: str,
    target: str,
    *,
    expected_wheel_sha256: str,
    engine_capture: dict[str, Any],
) -> dict[str, Any]:
    """Verify a fresh binding compile and its actual linked wheel member."""
    if (
        not nonce
        or record.get("schema") != 1
        or record.get("invocation_nonce") != nonce
    ):
        raise ValueError("XOR capture nonce mismatch")
    if re.fullmatch(r"[0-9a-f]{40}", commit) is None:
        raise ValueError("invalid XOR source revision")
    repo = repo.resolve(strict=True)
    if git_source_bytes(
        repo, "rev-parse", "HEAD"
    ).decode().strip() != commit or git_source_bytes(
        repo, "status", "--porcelain", "--untracked-files=normal"
    ):
        raise ValueError("XOR source is not the clean requested revision")
    cwd: object = record.get("cwd")
    engine_cwd: object = engine_capture.get("cwd")
    if (
        not isinstance(cwd, str)
        or not Path(cwd).is_absolute()
        or cwd != engine_cwd
        or engine_capture.get("invocation_nonce") != nonce
        or engine_capture.get("compiler_sha256") != compiler_digest
    ):
        raise ValueError("XOR compile source root mismatch")
    capture_root = Path(cwd).resolve(strict=False)
    environment = record.get("environment")
    # Build isolation may set SDK and deployment flags absent in the
    # verifier process. Compare the two actual production invocations.
    expected_environment = engine_capture.get("environment")
    if (
        not isinstance(expected_environment, dict)
        or environment != expected_environment
    ):
        raise ValueError("XOR compiler environment changed")
    compiler = Path(record["compiler"]).resolve(strict=True)
    if (
        digest_bytes(compiler.read_bytes()) != compiler_digest
        or record.get("compiler_sha256") != compiler_digest
        or record.get("target") != target
        or subprocess.run(
            [str(compiler), "--version"], check=True, stdout=subprocess.PIPE
        ).stdout.decode()
        != record.get("version")
    ):
        raise ValueError("XOR compiler identity mismatch")
    raw_argv: object = record.get("argv")
    if not isinstance(raw_argv, list):
        raise ValueError("unexpected XOR compiler invocation")
    values = cast(list[object], raw_argv)
    args = [value for value in values if isinstance(value, str)]
    if (
        len(args) != len(values)
        or len(args) < 2
        or Path(args[0]).resolve(strict=True) != compiler
        or args.count("-c") != 1
        or args.count("-o") != 1
        or [
            x
            for x in args
            if x in ("-std", "--std") or x.startswith(("-std=", "--std="))
        ]
        != [CXX_STANDARD]
        or sorted(x for x in args if x.startswith("-D"))
        != ["-DNDEBUG", "-DPY_SSIZE_T_CLEAN"]
        or any(
            x.startswith(("-U", "-Wp,", "@"))
            or x in ("-include", "-imacros", "-Xclang", "-undef")
            for x in args
        )
    ):
        raise ValueError("unexpected XOR compiler invocation")
    source_args = [
        (capture_root / arg).resolve(strict=False)
        for arg in args
        if Path(arg).name == "bindings.cpp"
    ]
    if source_args != [(capture_root / XOR_SOURCE).resolve(strict=False)]:
        raise ValueError("XOR compiler source mismatch")
    index = args.index("-o") + 1
    if index >= len(args):
        raise ValueError("missing XOR object output")
    obj = (capture_root / args[index]).resolve(strict=False)
    obj_digest: object = record.get("object_sha256")
    if (
        str(obj) != record.get("object")
        or obj.name != "bindings.o"
        or not isinstance(obj_digest, str)
        or re.fullmatch(r"[0-9a-f]{64}", obj_digest) is None
    ):
        raise ValueError("XOR binding object mismatch")
    macros = record.get("predefined_macros")
    if not isinstance(macros, str) or any(
        value not in macros.splitlines()
        for value in (
            "#define __CHAR_BIT__ 8",
            "#define __SIZEOF_INT__ 4",
            "#define __INT_MAX__ 2147483647",
        )
    ):
        raise ValueError("unsupported XOR integer ABI")
    raw_tree: object = record.get("xor_one_row_ast")
    if not isinstance(raw_tree, dict):
        raise ValueError("missing XOR typed AST")
    tree = normalize_xor_source_locations(cast(dict[str, Any], raw_tree), capture_root)
    raw_params: object = tree.get("inner", [])
    if not isinstance(raw_params, list):
        raise ValueError("missing XOR typed parameters")
    params = cast(list[object], raw_params)
    if len(params) < 3:
        raise ValueError("missing XOR typed parameters")
    for raw_param in (params[0], params[2]):
        if not isinstance(raw_param, dict):
            raise ValueError("missing XOR typed parameter")
        param = cast(dict[str, Any], raw_param)
        raw_type: object = param.get("type")
        if not isinstance(raw_type, dict):
            raise ValueError("missing XOR parameter type")
        ty = cast(dict[str, object], raw_type).get("desugaredQualType")
        if not isinstance(ty, str):
            raise ValueError("missing XOR uint64 type")
        size = {
            "unsigned long long": "__SIZEOF_LONG_LONG__",
            "unsigned long": "__SIZEOF_LONG__",
        }.get(ty)
        if size is None or f"#define {size} 8" not in macros.splitlines():
            raise ValueError("unsupported uint64 ABI")
    terms = elaborate_octal_one_row(tree)
    raw_caller: object = record.get("xor_caller_ast")
    if not isinstance(raw_caller, dict):
        raise ValueError("missing XOR caller typed AST")
    caller = normalize_xor_source_locations(
        cast(dict[str, Any], raw_caller), capture_root
    )
    caller_location: object = caller.get("loc")
    if (
        not isinstance(caller_location, dict)
        or cast(dict[str, object], caller_location).get("file") != XOR_HEADER
    ):
        raise ValueError("XOR caller declaration header mismatch")
    verify_xor_caller_ast(caller, tree)
    raw_seam: object = record.get("xor_seam_ast")
    if not isinstance(raw_seam, dict):
        raise ValueError("missing XOR seam typed AST")
    seam_fields = cast(dict[str, object], raw_seam)
    required_seam = {
        "issue",
        "band",
        "resolve",
        "selected",
        "populate",
        "projection",
        "query_type",
        "band_type",
        "read_state",
        "multiplier_field",
    }
    if set(seam_fields) != required_seam:
        raise ValueError("missing or unexpected XOR seam functions")
    seam_ast: dict[str, dict[str, Any]] = {}
    for name, node in seam_fields.items():
        if not isinstance(node, dict):
            raise ValueError("invalid XOR seam function")
        normalized = normalize_xor_source_locations(
            cast(dict[str, Any], node), capture_root
        )
        loc: object = normalized.get("loc")
        if (
            not isinstance(loc, dict)
            or cast(dict[str, object], loc).get("file") != XOR_QUERY
        ):
            raise ValueError("XOR seam declaration header mismatch")
        seam_ast[name] = normalized
    verify_xor_seam(
        seam_ast["issue"],
        seam_ast["band"],
        git_source_bytes(repo, "show", f"{commit}:{XOR_QUERY}"),
        resolve=seam_ast["resolve"],
        selected=seam_ast["selected"],
        populate=seam_ast["populate"],
        projection=seam_ast["projection"],
        query_type=seam_ast["query_type"],
        band_type=seam_ast["band_type"],
        read_state=seam_ast["read_state"],
        multiplier_field=seam_ast["multiplier_field"],
    )
    raw_entry: object = record.get("xor_entry_ast")
    if not isinstance(raw_entry, dict):
        raise ValueError("missing or invalid XOR entry typed AST")
    raw_entry_fields = cast(dict[object, object], raw_entry)
    entry_ast = {
        name: normalize_xor_source_locations(cast(dict[str, Any], node), capture_root)
        for name, node in raw_entry_fields.items()
        if isinstance(name, str) and isinstance(node, dict)
    }
    if len(entry_ast) != len(raw_entry_fields):
        raise ValueError("invalid XOR entry declaration")
    for node in entry_ast.values():
        entry_loc: object = node.get("loc")
        if (
            not isinstance(entry_loc, dict)
            or cast(dict[str, object], entry_loc).get("file") != XOR_QUERY
        ):
            raise ValueError("XOR entry declaration header mismatch")
    verify_xor_entry_capture(entry_ast)
    if (
        entry_ast["issue_source"] != seam_ast["issue"]
        or entry_ast["SourceQuery"] != seam_ast["query_type"]
    ):
        raise ValueError("XOR entry and seam originate from different captures")
    location: object = tree.get("loc")
    if (
        not isinstance(location, dict)
        or cast(dict[str, object], location).get("file") != XOR_HEADER
    ):
        raise ValueError("XOR declaration header mismatch")
    dependencies: object = record.get("dependencies")
    if not isinstance(dependencies, list):
        raise ValueError("missing XOR transitive dependencies")
    seen: dict[str, str] = {}
    entries: list[tuple[str, str]] = []
    project: set[str] = set()
    for raw_entry in cast(list[object], dependencies):
        if not isinstance(raw_entry, dict):
            raise ValueError("invalid XOR dependency")
        entry = cast(dict[str, object], raw_entry)
        dep_path = entry.get("path")
        digest = entry.get("sha256")
        if not isinstance(dep_path, str) or not isinstance(digest, str):
            raise ValueError("invalid XOR dependency identity")
        path = Path(dep_path)
        if not path.is_absolute():
            raise ValueError("relative XOR dependency")
        path = path.resolve(strict=False)
        if str(path) in seen:
            if seen[str(path)] != digest:
                raise ValueError("conflicting XOR dependency")
            continue
        seen[str(path)] = digest
        try:
            relative = path.relative_to(capture_root).as_posix()
        except ValueError:
            identity = "external:" + digest_bytes(str(path).encode())
            actual = digest_bytes(path.read_bytes())
        else:
            project.add(relative)
            identity = "source:" + relative
            actual = digest_bytes(
                git_source_bytes(repo, "show", f"{commit}:{relative}")
            )
            if digest_bytes((repo / relative).read_bytes()) != actual:
                raise ValueError("live XOR project input changed")
        if actual != digest:
            raise ValueError("XOR dependency changed")
        entries.append((identity, actual))
    if not {XOR_SOURCE, XOR_HEADER, XOR_QUERY}.issubset(project):
        raise ValueError("missing XOR source or header dependency")
    verify_octal_bit_width_qualification(
        tree, git_source_bytes(repo, "show", f"{commit}:{XOR_HEADER}")
    )
    if contains_volatile_reference(json.dumps([tree, caller])):
        raise ValueError("XOR AST contains a volatile path")
    if digest_bytes(wheel.read_bytes()) != expected_wheel_sha256:
        raise ValueError("XOR wheel digest mismatch")
    matches = [link for link in links if link.get("xor_binding_object") == str(obj)]
    if len(matches) != 1:
        raise ValueError("missing or duplicate XOR binding link")
    link = matches[0]
    raw_link_args: object = link.get("argv")
    if not isinstance(raw_link_args, list):
        raise ValueError("XOR link provenance mismatch")
    link_values = cast(list[object], raw_link_args)
    link_args = [value for value in link_values if isinstance(value, str)]
    if (
        len(link_args) != len(link_values)
        or not link_args
        or Path(link_args[0]).resolve(strict=True) != compiler
        or link.get("schema") != 1
        or link.get("invocation_nonce") != nonce
        or link.get("compiler_sha256") != compiler_digest
        or link.get("xor_binding_object_sha256") != record.get("object_sha256")
        or link.get("xor_compile_argv_sha256")
        != digest_bytes(json.dumps(args, separators=(",", ":")).encode())
        or abi_options(link_args) != abi_options(args)
    ):
        raise ValueError("XOR link provenance mismatch")
    link_cwd = Path(link["cwd"])
    if not link_cwd.is_absolute() or link_cwd.resolve(strict=False) != capture_root:
        raise ValueError("XOR link source root mismatch")
    object_args = [
        (link_cwd / item).resolve(strict=False)
        for item in link_args
        if Path(item).name == "bindings.o"
    ]
    if object_args != [obj] or link_args.count("-o") != 1:
        raise ValueError("XOR linked object mismatch")
    output_index = link_args.index("-o") + 1
    if output_index >= len(link_args):
        raise ValueError("missing XOR linked output")
    output = (link_cwd / link_args[output_index]).resolve(strict=False)
    if (
        str(output) != link.get("output")
        or not output.name.startswith("_reverse_quotients.")
        or not output.name.endswith(".so")
    ):
        raise ValueError("unexpected XOR linked output")
    member = "number_compiler/kernels/" + output.name
    members = wheel_package_bytes(wheel)
    if member not in members or digest_bytes(members[member]) != link.get(
        "output_sha256"
    ):
        raise ValueError("XOR linked member differs from wheel")
    return {
        "schema": 1,
        "source_commit": commit,
        "source_tree": git_source_bytes(repo, "rev-parse", f"{commit}^{{tree}}")
        .decode()
        .strip(),
        "compiler_sha256": compiler_digest,
        "target": target,
        "environment_sha256": digest_bytes(
            json.dumps(environment, sort_keys=True, separators=(",", ":")).encode()
        ),
        "compile_argv_sha256": digest_bytes(
            json.dumps(args, separators=(",", ":")).encode()
        ),
        "link_argv_sha256": digest_bytes(
            json.dumps(link_args, separators=(",", ":")).encode()
        ),
        "dependencies_sha256": digest_bytes(
            json.dumps(sorted(entries), separators=(",", ":")).encode()
        ),
        "binding_object_sha256": record["object_sha256"],
        "wheel_sha256": expected_wheel_sha256,
        "wheel_member": member,
        "wheel_member_sha256": link["output_sha256"],
        "ast": tree,
        "caller_ast": caller,
        "seam_ast": seam_ast,
        "entry_ast": entry_ast,
        "hol_digits": terms[0],
        "hol_outlet": terms[1],
    }

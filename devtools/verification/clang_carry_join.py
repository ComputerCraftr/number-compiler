"""Verify a fresh Clang capture and construct its portable wheel proposal.

This is an evidence check, not an Isabelle theorem or a release seal. Its
caller must control the package process and provide the nonce used by that
process; existing captures without such a join cannot be upgraded.
"""

import hashlib
import json
import re
import subprocess
from pathlib import Path
from typing import Any, cast

from devtools.checks.durable_receipts import contains_volatile_reference
from devtools.clang_carry_compiler import (
    check_captured_native_inputs,
    native_toolchain_roots,
)
from devtools.verification.clang_carry_ast import elaborate_relative_cell
from devtools.verification.clang_carry_caller import check_dense_wave
from devtools.verification.clang_carry_link import verify_portable_engine_links
from number_compiler.kernels._native_build import CXX_STANDARD

SOURCE = "src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp"
HEADER = "src/number_compiler/kernels/native_reverse/relative_return.hpp"
HOL_PROPOSAL = "m * ((m * (d mod q) + l div q) mod q) + (m * (r mod q) + d div q) div q"


def digest_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_source_bytes(repo: Path, *args: str) -> bytes:
    return subprocess.run(
        ["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE
    ).stdout


def _canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def portable_capture(
    record: dict[str, Any],
    repo: Path,
    commit: str,
    nonce: str,
    wheel: Path,
    expected_compiler_sha256: str,
    expected_target: str,
) -> dict[str, Any]:
    """Check inputs while they exist; return a projection without scratch paths.

    The recorded target is the compiler's default ``-dumpmachine`` value;
    effective target and SDK options remain part of the captured argv and link
    checks, not an independently verified effective target assertion.
    """
    if (
        record.get("schema") != 1
        or record.get("invocation_nonce") != nonce
        or not nonce
    ):
        raise ValueError("capture nonce mismatch")
    if re.fullmatch(r"[0-9a-f]{40}", commit) is None:
        raise ValueError("expected a full SHA-1 commit")
    if git_source_bytes(repo, "rev-parse", "HEAD").decode().strip() != commit:
        raise ValueError("wrong source revision")
    if git_source_bytes(repo, "status", "--porcelain", "--untracked-files=normal"):
        raise ValueError("source checkout is dirty")
    tree = git_source_bytes(repo, "rev-parse", f"{commit}^{{tree}}").decode().strip()
    compiler = Path(record["compiler"])
    if (
        digest_bytes(compiler.read_bytes()) != record["compiler_sha256"]
        or record["compiler_sha256"] != expected_compiler_sha256
        or record["target"] != expected_target
    ):
        raise ValueError("compiler changed")
    if (
        subprocess.run(
            [str(compiler), "--version"], check=True, stdout=subprocess.PIPE
        ).stdout.decode()
        != record["version"]
    ):
        raise ValueError("compiler version changed")
    raw_args: object = record["argv"]
    if not isinstance(raw_args, list):
        raise ValueError("unexpected compiler invocation")
    objects = cast(list[object], raw_args)
    args = [arg for arg in objects if isinstance(arg, str)]
    if (
        len(args) != len(objects)
        or len(args) < 2
        or Path(args[0]).resolve() != compiler.resolve()
        or args.count("-c") != 1
        or args.count(SOURCE) != 1
        or [
            arg
            for arg in args
            if arg in ("-std", "--std") or arg.startswith(("-std=", "--std="))
        ]
        != [CXX_STANDARD]
    ):
        raise ValueError("unexpected compiler invocation")
    defines = [arg for arg in args if arg.startswith("-D")]
    if sorted(defines) != ["-DNDEBUG", "-DPY_SSIZE_T_CLEAN"] or any(
        arg.startswith(("-U", "-Wp,", "@"))
        or arg in ("-include", "-imacros", "-Xclang", "-undef")
        for arg in args
    ):
        raise ValueError("unsupported compiler macro configuration")
    macros = record["predefined_macros"]
    for macro in ("#define __CHAR_BIT__ 8", "#define __SIZEOF_INT__ 4"):
        if macro not in macros.splitlines():
            raise ValueError("unsupported integer ABI")
    hol_expression = elaborate_relative_cell(record["relative_cell_ast"])
    caller = check_dense_wave(record["dense_wave_ast"])
    location = record["relative_cell_ast"].get("loc", {})
    if location.get("file") != HEADER:
        raise ValueError("carry declaration is not from the expected header")
    root = Path(record["cwd"])
    if not root.is_absolute():
        raise ValueError("capture source root is not absolute")
    system_roots = native_toolchain_roots(compiler)
    policy_nodes = check_captured_native_inputs(
        (record["relative_cell_ast"], record["dense_wave_ast"]),
        record["dependencies"],
        root,
        system_roots,
        allow_retired_project=True,
    )
    policy = {
        "scope": "captured-ast-direct-io-and-preprocessor-dependencies",
        "nodes": policy_nodes,
        "source_root": str(repo.resolve(strict=True)),
        "trusted_system_roots": [str(path) for path in system_roots],
    }
    if record.get("input_policy") != policy:
        raise ValueError("native input policy evidence changed")
    entries: list[tuple[str, str]] = []
    project: set[str] = set()
    seen: dict[str, str] = {}
    for dependency in record["dependencies"]:
        path = Path(dependency["path"])
        if not path.is_absolute():
            raise ValueError("invalid dependency")
        if str(path) in seen:
            if seen[str(path)] != dependency["sha256"]:
                raise ValueError("conflicting duplicate dependency")
            continue
        seen[str(path)] = dependency["sha256"]
        try:
            relative = path.relative_to(root).as_posix()
        except ValueError:
            identity = "external:" + digest_bytes(str(path).encode())
            actual = digest_bytes(path.read_bytes())
        else:
            if ".." in Path(relative).parts:
                raise ValueError("escaping project dependency")
            project.add(relative)
            identity = "source:" + relative
            actual = digest_bytes(
                git_source_bytes(repo, "show", f"{commit}:{relative}")
            )
        if actual != dependency["sha256"]:
            raise ValueError("dependency changed")
        entries.append((identity, actual))
    if not {SOURCE, HEADER}.issubset(project):
        raise ValueError("missing source or carry header dependency")
    ast = record["relative_cell_ast"]
    if contains_volatile_reference(json.dumps([ast, caller])):
        raise ValueError("AST contains a volatile path")
    return {
        "schema": 3,
        "source_commit": commit,
        "source_tree": tree,
        "wheel_sha256": digest_bytes(wheel.read_bytes()),
        "compiler_sha256": record["compiler_sha256"],
        "compiler_version_sha256": digest_bytes(record["version"].encode()),
        "target": record["target"],
        "environment_sha256": digest_bytes(_canonical(record["environment"])),
        "argv_sha256": digest_bytes(_canonical(args)),
        "macros_sha256": digest_bytes(macros.encode()),
        "dependencies_sha256": digest_bytes(_canonical(sorted(entries))),
        "input_policy": {
            "scope": policy["scope"],
            "nodes": policy_nodes,
            "trusted_system_roots_sha256": digest_bytes(
                _canonical(policy["trusted_system_roots"])
            ),
        },
        "dependency_count": len(entries),
        "dependency_occurrences": len(record["dependencies"]),
        "source_dependencies": sorted(
            (identity.removeprefix("source:"), digest)
            for identity, digest in entries
            if identity.startswith("source:")
        ),
        "ast_sha256": digest_bytes(_canonical(ast)),
        "ast": ast,
        "caller_ast": caller,
        "caller_ast_sha256": digest_bytes(_canonical(caller)),
        "caller_scope": "dense-wave physical ticks modulo four equals two",
        "elaboration": "clang-relative-cell-v1",
        "hol_proposal": HOL_PROPOSAL,
        "hol_expression_ast": hol_expression,
        "trusted_frontend": "clang-json-and-narrow-python-checker",
    }


def verify_portable(
    proposal: dict[str, Any], repo: Path, wheel: Path, *, expected_sha256: str
) -> None:
    """Recheck a caller-authenticated join, source, wheel and typed proposal.

    The digest must come from an independently retained guarded receipt. This
    check cannot reconstruct or recheck the original external header files.
    """
    if digest_bytes(_canonical(proposal)) != expected_sha256:
        raise ValueError("portable join digest mismatch")
    if (
        proposal.get("schema") not in (1, 2, 3)
        or proposal.get("elaboration") != "clang-relative-cell-v1"
        or proposal.get("hol_proposal") != HOL_PROPOSAL
    ):
        raise ValueError("elaboration mismatch")
    commit = proposal["source_commit"]
    if (
        git_source_bytes(repo, "rev-parse", f"{commit}^{{tree}}").decode().strip()
        != proposal["source_tree"]
    ):
        raise ValueError("source tree mismatch")
    if digest_bytes(wheel.read_bytes()) != proposal["wheel_sha256"]:
        raise ValueError("wheel mismatch")
    if proposal.get("scope") == "scoped-native-package-diagnostic":
        verification = proposal.get("wheel_verification", {})
        if (
            proposal.get("wheel") != wheel.name
            or verification.get("wheel") != wheel.name
            or verification.get("wheel_sha256") != proposal["wheel_sha256"]
        ):
            raise ValueError("wheel verification mismatch")
        if proposal["schema"] in (2, 3):
            verify_portable_engine_links(proposal["engine_links"], wheel)
    dependencies = proposal["source_dependencies"]
    names: set[str] = set()
    for path, digest in dependencies:
        if path in names or path.startswith("/") or ".." in Path(path).parts:
            raise ValueError("invalid source dependency")
        names.add(path)
        if digest_bytes(git_source_bytes(repo, "show", f"{commit}:{path}")) != digest:
            raise ValueError("source dependency mismatch")
    if not {SOURCE, HEADER}.issubset(names):
        raise ValueError("missing source dependency")
    ast = proposal["ast"]
    if digest_bytes(_canonical(ast)) != proposal["ast_sha256"]:
        raise ValueError("AST digest mismatch")
    expression = elaborate_relative_cell(ast)
    if proposal["schema"] == 3 and proposal.get("hol_expression_ast") != expression:
        raise ValueError("AST elaboration mismatch")
    if ast.get("loc", {}).get("file") != HEADER:
        raise ValueError("AST header mismatch")
    if proposal["schema"] in (2, 3):
        caller = proposal["caller_ast"]
        if digest_bytes(_canonical(caller)) != proposal["caller_ast_sha256"]:
            raise ValueError("caller AST digest mismatch")
        if check_dense_wave(caller) != caller:
            raise ValueError("noncanonical caller AST")
        if (
            proposal.get("caller_scope")
            != "dense-wave physical ticks modulo four equals two"
        ):
            raise ValueError("caller scope mismatch")

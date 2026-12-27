"""Fresh-capture proposal binding rejects changed inputs and false joins."""

import copy
import hashlib
import json
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

from devtools.clang_carry_compiler import (
    check_captured_native_inputs,
    native_toolchain_roots,
)
from devtools.verification.clang_carry_hol import relative_cell_theory
from devtools.verification.clang_carry_join import (
    HEADER,
    SOURCE,
    portable_capture,
    verify_portable,
)
from number_compiler.kernels._native_build import CXX_STANDARD
from tests.repository.test_clang_carry_ast import clang_ast_for_source
from tests.repository.test_clang_carry_caller import dense_wave_ast
from tests.support.native_cpp import require_clangxx


def test_portable_capture_requires_exact_inputs(tmp_path: Path) -> None:
    compiler_name = require_clangxx()
    compiler = Path(compiler_name).resolve()
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    actual_header = Path(__file__).resolve().parents[2] / HEADER
    header = actual_header.read_bytes()
    source = b"// source fixture\n"
    for name, data in ((HEADER, header), (SOURCE, source)):
        target = repo / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    template = Path(
        "proofs/isabelle/shared/arithmetic/clang_carry/Clang_Imported_Relative_Cell.thy.in"
    )
    (repo / template).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(Path(__file__).resolve().parents[2] / template, repo / template)
    subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
    subprocess.run(
        [
            "git",
            "-C",
            str(repo),
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "-qm",
            "fixture",
        ],
        check=True,
    )
    commit = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    function = (
        header.decode()
        .split("constexpr int relative_cell", 1)[1]
        .split("inline unsigned relative_matches", 1)[0]
    )
    ast = clang_ast_for_source("constexpr int relative_cell" + function)
    ast["loc"] = {"file": HEADER}
    stage = tmp_path / "stage"
    for name, data in ((HEADER, header), (SOURCE, source)):
        target = stage / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    wheel = tmp_path / "candidate.whl"
    wheel.write_bytes(b"fixture wheel")

    def digest(data: bytes) -> str:
        return hashlib.sha256(data).hexdigest()

    compiler_sha = digest(compiler.read_bytes())
    version = subprocess.run(
        [str(compiler), "--version"], check=True, capture_output=True, text=True
    ).stdout
    record: dict[str, Any] = {
        "schema": 1,
        "invocation_nonce": "fresh",
        "cwd": str(stage),
        "compiler": str(compiler),
        "compiler_sha256": compiler_sha,
        "target": "fixture-target",
        "version": version,
        "argv": [
            str(compiler),
            CXX_STANDARD,
            "-DNDEBUG",
            "-DPY_SSIZE_T_CLEAN",
            "-c",
            SOURCE,
        ],
        "environment": {},
        "predefined_macros": "#define __CHAR_BIT__ 8\n#define __SIZEOF_INT__ 4\n",
        "relative_cell_ast": ast,
        "dense_wave_ast": dense_wave_ast(),
        "dependencies": [
            {"path": str(stage / name), "sha256": digest(data)}
            for name, data in ((HEADER, header), (SOURCE, source))
        ],
    }

    trusted_roots = native_toolchain_roots(compiler)
    record["input_policy"] = {
        "scope": "captured-ast-direct-io-and-preprocessor-dependencies",
        "nodes": check_captured_native_inputs(
            (record["relative_cell_ast"], record["dense_wave_ast"]),
            record["dependencies"],
            stage,
            trusted_roots,
        ),
        "source_root": str(repo.resolve()),
        "trusted_system_roots": [str(path) for path in trusted_roots],
    }

    def check(
        value: dict[str, Any], nonce: str = "fresh", target: str = "fixture-target"
    ) -> dict[str, Any]:
        return portable_capture(value, repo, commit, nonce, wheel, compiler_sha, target)

    result = check(record)
    shutil.rmtree(stage)
    assert check(record) == result
    assert result["dependency_count"] == 2
    changed_policy = copy.deepcopy(record)
    changed_policy["input_policy"]["nodes"] += 1
    with pytest.raises(ValueError, match="input policy evidence"):
        check(changed_policy)
    assert str(tmp_path) not in str(result)

    def seal(value: dict[str, object]) -> str:
        return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())

    theory = relative_cell_theory(result, repo, wheel, expected_sha256=seal(result))
    assert result["hol_expression_ast"] in theory
    assert "definition clang_imported_relative_cell" in theory
    tracked_theory = (
        Path(__file__).resolve().parents[2]
        / "proofs/isabelle/shared/arithmetic/clang_carry/Clang_Imported_Relative_Cell.thy"
    )
    assert theory == tracked_theory.read_text()
    verify_portable(result, repo, wheel, expected_sha256=seal(result))
    wheel.write_bytes(b"changed wheel")
    with pytest.raises(ValueError, match="wheel"):
        verify_portable(result, repo, wheel, expected_sha256=seal(result))
    wheel.write_bytes(b"fixture wheel")
    altered = copy.deepcopy(result)
    altered["ast_sha256"] = "0" * 64
    with pytest.raises(ValueError, match="AST"):
        verify_portable(altered, repo, wheel, expected_sha256=seal(altered))
    with pytest.raises(ValueError, match="join digest"):
        verify_portable(result, repo, wheel, expected_sha256="0" * 64)
    altered = copy.deepcopy(result)
    altered["hol_proposal"] = "0"
    with pytest.raises(ValueError, match="elaboration"):
        verify_portable(altered, repo, wheel, expected_sha256=seal(altered))
    altered = copy.deepcopy(result)
    altered["hol_expression_ast"] = "0"
    with pytest.raises(ValueError, match="AST elaboration"):
        verify_portable(altered, repo, wheel, expected_sha256=seal(altered))
    with pytest.raises(ValueError, match="AST elaboration"):
        relative_cell_theory(altered, repo, wheel, expected_sha256=seal(altered))
    altered = copy.deepcopy(result)
    altered["source_dependencies"][0] = ("../escape", "0" * 64)
    with pytest.raises(ValueError, match="source dependency"):
        verify_portable(altered, repo, wheel, expected_sha256=seal(altered))
    with pytest.raises(ValueError, match="nonce"):
        check(record, nonce="other")
    with pytest.raises(ValueError, match="compiler"):
        check(record, target="other-target")
    for option in ("-std=c++17", "--std=c++17", CXX_STANDARD, "-std"):
        changed = copy.deepcopy(record)
        changed["argv"].append(option)
        with pytest.raises(ValueError, match="compiler invocation"):
            check(changed)
    bad_macro = copy.deepcopy(record)
    bad_macro["argv"].append("-DNUMBER_COMPILER_REV10_DISPATCH_TEST")
    with pytest.raises(ValueError, match="macro configuration"):
        check(bad_macro)
    changed = copy.deepcopy(record)
    changed["dependencies"][0]["sha256"] = "0" * 64
    with pytest.raises(ValueError, match="dependency"):
        check(changed)
    missing = copy.deepcopy(record)
    missing["dependencies"].pop()
    with pytest.raises(ValueError, match="missing source"):
        check(missing)
    changed = copy.deepcopy(record)
    changed["relative_cell_ast"]["inner"][-1]["inner"][-1]["inner"][0]["opcode"] = "-"
    with pytest.raises(ValueError):
        check(changed)
    (repo / SOURCE).write_bytes(b"changed")
    with pytest.raises(ValueError, match="dirty"):
        check(record)
    with pytest.raises(ValueError, match="live theory source"):
        relative_cell_theory(result, repo, wheel, expected_sha256=seal(result))

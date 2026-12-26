"""Check the real caller's phase, zero padding, cell call and output shape."""

import copy
import json
import shutil
import subprocess
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.verification.clang_carry_ast import ast_children
from devtools.verification.clang_carry_caller import check_dense_wave


def dense_wave_ast() -> dict[str, Any]:
    compiler = shutil.which("clang++")
    if compiler is None:
        pytest.skip("Clang is required for the source import pilot")
    root = Path(__file__).resolve().parents[2]
    command = [
        compiler,
        "-std=c++20",
        "-fsyntax-only",
        "-Xclang",
        "-ast-dump=json",
        "-Xclang",
        "-ast-dump-filter=dense_wave",
        "src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp",
    ]
    output = subprocess.run(
        command, cwd=root, check=True, capture_output=True, text=True, timeout=30
    ).stdout
    data: object = json.loads(output)
    if not isinstance(data, dict):
        raise ValueError("Clang returned a non-object AST")
    return cast(dict[str, Any], data)


def test_dense_wave_remainder_two_shape_rejects_changed_caller() -> None:
    fragment = check_dense_wave(dense_wave_ast())
    assert check_dense_wave(fragment) == fragment
    root = fragment["inner"][-1]["inner"][-1]
    for key, expected in (("phase", "4"), ("padding", "2")):
        changed = copy.deepcopy(fragment)
        branch = changed["inner"][-1]["inner"][-1]
        loop = next(
            item
            for item in branch["inner"][1]["inner"]
            if item.get("kind") == "ForStmt"
        )
        pending = [
            branch["inner"][0] if key == "phase" else loop["inner"][-1]["inner"][0]
        ]
        found = False
        while pending:
            node = pending.pop()
            if node.get("kind") == "IntegerLiteral" and node.get("value") == expected:
                node["value"] = "3"
                found = True
                break
            pending.extend(ast_children(node))
        assert found
        with pytest.raises(ValueError):
            check_dense_wave(changed)
    changed = copy.deepcopy(fragment)
    changed["inner"][-1]["inner"][-1]["expansionLoc"] = {"line": 1}
    with pytest.raises(ValueError, match="macro"):
        check_dense_wave(changed)
    assert root["kind"] == "IfStmt"

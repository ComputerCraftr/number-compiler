"""Check the real caller's phase, zero padding, cell call and output shape."""

import copy
from pathlib import Path
from typing import Any

import pytest

from devtools.verification.clang_carry_ast import ast_children
from devtools.verification.clang_carry_caller import check_dense_wave
from tests.support.native_cpp import clang_ast


def dense_wave_ast() -> dict[str, Any]:
    root = Path(__file__).resolve().parents[2]
    return clang_ast(
        "dense_wave",
        source="src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp",
        cwd=root,
        timeout=30,
    )


def test_dense_wave_remainder_two_shape_rejects_changed_caller() -> None:
    fragment = check_dense_wave(dense_wave_ast())
    assert check_dense_wave(fragment) == fragment
    for key, replacement in (("id", "other"), ("constexpr", False), ("value", "11")):
        altered = copy.deepcopy(fragment)
        variable = altered["inner"][-1]["inner"][0]["inner"][0]
        if key == "value":
            variable["inner"][0][key] = replacement
        else:
            variable[key] = replacement
        with pytest.raises(ValueError, match="radix"):
            check_dense_wave(altered)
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

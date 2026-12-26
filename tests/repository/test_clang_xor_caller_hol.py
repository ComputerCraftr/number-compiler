"""The caller theory comes from the same typed geometry and selected AST."""

import copy
from pathlib import Path

import pytest

from devtools.verification.clang_xor_caller_ast import elaborate_xor_caller_guards
from devtools.verification.clang_xor_caller_hol import (
    XOR_CALLER_TEMPLATE,
    render_xor_caller_theory,
)
from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row_extent
from tests.support.native_cpp import clang_ast

_HEADER = "src/number_compiler/kernels/native_reverse/octal_word_action.hpp"


def test_caller_guard_terms_and_tampering() -> None:
    root = Path(__file__).resolve().parents[2]
    caller = clang_ast("octal_word", source=_HEADER, cwd=root)
    row = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    terms = elaborate_xor_caller_guards(caller, row)
    extent = elaborate_octal_one_row_extent(row)
    assert extent == "((((clang_xor_bit_width digits) + 2) div 3) mod 2^32)"
    assert terms[0] == "(3 * width)"
    assert terms[1] == "((1 * 2^bits) - 1)"
    assert "(width > 20)" in terms[2]
    assert "(source OR reflected)" in terms[3]
    assert "(inlet \\<ge> mode)" in terms[4]
    template = (root / XOR_CALLER_TEMPLATE).read_text()
    theory = render_xor_caller_theory(template, caller, row)
    assert "@XOR_" not in theory
    assert theory.encode() == (root / XOR_CALLER_TEMPLATE.with_suffix("")).read_bytes()
    assert all(term in theory for term in terms)
    assert extent in theory
    with pytest.raises(ValueError, match="marker"):
        render_xor_caller_theory(template.replace("@XOR_CALLER_BITS@", ""), caller, row)
    changed = copy.deepcopy(caller)
    selected = next(node for node in changed["inner"] if node.get("name") == "selected")
    nodes = [selected]
    while nodes:
        node = nodes.pop()
        if node.get("opcode") == ">=":
            node["opcode"] = ">"
            break
        nodes.extend(node.get("inner", []))
    else:
        raise AssertionError("selected inlet guard missing")
    with pytest.raises(ValueError):
        render_xor_caller_theory(template, changed, row)

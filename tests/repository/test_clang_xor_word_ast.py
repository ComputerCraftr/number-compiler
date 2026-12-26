"""The XOR row importer only accepts the actual supported typed operation."""

import copy
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row
from devtools.verification.clang_xor_word_hol import render_octal_word_theory
from tests.support.native_cpp import clang_ast

_HEADER = "src/number_compiler/kernels/native_reverse/octal_word_action.hpp"


def test_actual_octal_row_ast_and_mutations() -> None:
    root = Path(__file__).resolve().parents[2]
    tree = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    digits, outlet = elaborate_octal_one_row(tree)
    assert " XOR " in digits and " AND mask" in digits
    assert "mod 2^64" in digits and "div 2^bits" in outlet and "mod 2^32" in outlet

    template = (
        root
        / "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Word_Row.thy.in"
    ).read_text()
    theory = render_octal_word_theory(template, tree)
    assert digits in theory and outlet in theory and "@XOR_WORD_" not in theory
    assert "lemma clang_xor_" not in theory
    check = (
        root
        / "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Word_Check.thy.in"
    ).read_text()
    assert "imports XOR_Imported_Word_Row" in check
    assert "lemma clang_xor_one_row_guarded_word:" in check
    with pytest.raises(ValueError, match="exactly one marker"):
        render_octal_word_theory(template.replace("@XOR_WORD_DIGITS@", ""), tree)

    altered = copy.deepcopy(tree)
    body = cast(list[dict[str, Any]], altered["inner"])[-1]
    statements = cast(list[dict[str, Any]], body["inner"])
    declaration = cast(list[dict[str, Any]], statements[1]["inner"])[0]
    operation = cast(list[dict[str, Any]], declaration["inner"])[0]
    operation["opcode"] = "|"
    with pytest.raises(ValueError):
        elaborate_octal_one_row(altered)

    mistyped = copy.deepcopy(tree)
    cast(list[dict[str, Any]], mistyped["inner"])[0]["type"]["qualType"] = "int"
    with pytest.raises(ValueError):
        elaborate_octal_one_row(mistyped)

    deep = copy.deepcopy(tree)
    body = cast(list[dict[str, Any]], deep["inner"])[-1]
    statements = cast(list[dict[str, Any]], body["inner"])
    declaration = cast(list[dict[str, Any]], statements[0]["inner"])[0]
    expression = cast(list[dict[str, Any]], declaration["inner"])[0]
    for _ in range(60):
        expression = {
            "kind": "ParenExpr",
            "type": {"qualType": "std::uint64_t"},
            "inner": [expression],
        }
    declaration["inner"] = [expression]
    with pytest.raises(ValueError, match="traversal budget"):
        elaborate_octal_one_row(deep)

    source = (root / _HEADER).read_text()
    assert "source ^ product" in source
    modified = source.replace("source ^ product", "source | product", 1)
    altered_header = clang_ast("octal_word::one_row", source="-", source_text=modified)
    with pytest.raises(ValueError):
        elaborate_octal_one_row(altered_header)

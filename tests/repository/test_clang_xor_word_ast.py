"""The XOR row importer only accepts the actual supported typed operation."""

import copy
import json
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.clang_carry_compiler import select_xor_namespace
from devtools.verification.clang_xor_caller_ast import verify_xor_caller_ast
from devtools.verification.clang_xor_word_ast import (
    elaborate_octal_one_row,
    verify_octal_bit_width_qualification,
)
from devtools.verification.clang_xor_word_hol import render_octal_word_theory
from tests.support.native_cpp import clang_ast

_HEADER = "src/number_compiler/kernels/native_reverse/octal_word_action.hpp"


def _declaration(node: dict[str, Any], index: int) -> dict[str, Any]:
    body = cast(list[dict[str, Any]], node["inner"])[-1]
    statements = cast(list[dict[str, Any]], body["inner"])
    return cast(list[dict[str, Any]], statements[index]["inner"])[0]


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
        / "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Word_Check.thy"
    ).read_text()
    assert "imports XOR_Imported_Word_Row" in check
    assert "lemma clang_xor_one_row_guarded_word:" in check
    with pytest.raises(ValueError, match="exactly one marker"):
        render_octal_word_theory(template.replace("@XOR_WORD_DIGITS@", ""), tree)

    reordered = copy.deepcopy(tree)
    params = cast(list[dict[str, Any]], reordered["inner"])
    params[0], params[2] = params[2], params[0]
    with pytest.raises(ValueError, match="wrong selected octal parameter"):
        elaborate_octal_one_row(reordered)

    altered = copy.deepcopy(tree)
    declaration = _declaration(altered, 1)
    operation = cast(list[dict[str, Any]], declaration["inner"])[0]
    operation["opcode"] = "|"
    with pytest.raises(ValueError):
        elaborate_octal_one_row(altered)

    mistyped = copy.deepcopy(tree)
    cast(list[dict[str, Any]], mistyped["inner"])[0]["type"]["qualType"] = "int"
    with pytest.raises(ValueError):
        elaborate_octal_one_row(mistyped)

    deep = copy.deepcopy(tree)
    declaration = _declaration(deep, 0)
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


def test_selected_caller_ast_guards_and_delegation() -> None:
    root = Path(__file__).resolve().parents[2]
    header = (root / _HEADER).read_text()
    namespace = clang_ast("octal_word", source=_HEADER, cwd=root)
    row = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    verify_xor_caller_ast(namespace, row)
    for before, after in (
        ("max_word_digits = 20", "max_word_digits = 19"),
        ("paired_mode = 93", "paired_mode = 92"),
        ("source | reflected", "source | source"),
        ("source | reflected", "source & reflected"),
        (
            "geometry({source | reflected, width, mode})",
            "geometry({source | reflected, mode, width})",
        ),
        ("inlet >= mode", "inlet > mode"),
        (
            "return one_row(source, bounds, reflected, mode, inlet)",
            "return one_row(reflected, bounds, source, mode, inlet)",
        ),
    ):
        assert before in header
        altered = clang_ast(
            "octal_word", source="-", source_text=header.replace(before, after)
        )
        with pytest.raises(ValueError):
            verify_xor_caller_ast(altered, row)


def test_caller_namespace_stream_requires_unique_declaration() -> None:
    namespace = {"kind": "NamespaceDecl", "name": "octal_word"}
    unrelated = {"kind": "FunctionDecl", "name": "octal_word_selected_action"}
    encoded = (json.dumps(unrelated) + json.dumps(namespace)).encode()
    assert select_xor_namespace(encoded) == namespace
    with pytest.raises(ValueError, match="one octal word namespace"):
        select_xor_namespace(encoded + json.dumps(namespace).encode())
    with pytest.raises(ValueError, match="one octal word namespace"):
        select_xor_namespace(json.dumps(unrelated).encode())


def test_bit_width_qualification_uses_captured_source_range() -> None:
    root = Path(__file__).resolve().parents[2]
    header = (root / _HEADER).read_bytes()
    row = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    verify_octal_bit_width_qualification(row, header)
    changed = header.replace(b"std::bit_width", b"bad::bit_width", 1)
    assert changed != header
    with pytest.raises(ValueError, match="qualification changed"):
        verify_octal_bit_width_qualification(row, changed)
    modified = copy.deepcopy(row)
    pending = [modified]
    while pending:
        node = pending.pop()
        if node.get("referencedDecl", {}).get("name") == "bit_width":
            node["foundReferencedDecl"]["kind"] = "FunctionDecl"
            break
        pending.extend(node.get("inner", []))
    else:
        raise AssertionError("typed bit-width call missing")
    with pytest.raises(ValueError, match="template reference"):
        verify_octal_bit_width_qualification(modified, header)

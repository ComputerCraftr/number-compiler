"""The production XOR join refuses changed guard order and seam wiring."""

import copy
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.verification.clang_xor_seam import verify_xor_seam
from tests.support.native_cpp import clang_ast

_QUERY = "src/number_compiler/kernels/native_reverse/xor_rational_query.hpp"


def _body(node: dict[str, Any]) -> list[dict[str, Any]]:
    return cast(
        list[dict[str, Any]],
        next(x for x in node["inner"] if x.get("kind") == "CompoundStmt")["inner"],
    )


def _narrow(comparison: dict[str, Any]) -> None:
    original = comparison["inner"][0]
    comparison["inner"][0] = {
        "kind": "ImplicitCastExpr",
        "castKind": "IntegralCast",
        "type": {"qualType": "unsigned int"},
        "inner": [
            {
                "kind": "CXXStaticCastExpr",
                "castKind": "IntegralCast",
                "type": {"qualType": "unsigned char"},
                "inner": [original],
            }
        ],
    }


def test_actual_xor_seam_and_mutations() -> None:
    root = Path(__file__).resolve().parents[2]
    source = (root / _QUERY).read_bytes()
    issue = clang_ast("xor_rational_query::issue_source", source=_QUERY, cwd=root)
    band = clang_ast("xor_rational_query::Source::band", source=_QUERY, cwd=root)
    verify_xor_seam(issue, band, source)

    for mutation in ("inverted", "narrowed", "signed", "wrong-port"):
        changed = copy.deepcopy(issue)
        comparison = _body(changed)[12]["inner"][2]["inner"][4]["inner"][0]
        if mutation == "inverted":
            comparison["opcode"] = "=="
        elif mutation == "narrowed":
            _narrow(comparison)
        elif mutation == "signed":
            comparison["inner"][1]["type"]["qualType"] = "int"
        else:
            comparison["inner"][1]["inner"][0]["name"] = "outlet"
        with pytest.raises(ValueError, match="comparison"):
            verify_xor_seam(changed, band, source)

    changed = copy.deepcopy(issue)
    branch = _body(changed)[12]["inner"][2]["inner"]
    branch[4], branch[5] = branch[5], branch[4]
    with pytest.raises(ValueError, match="order"):
        verify_xor_seam(changed, band, source)

    changed = copy.deepcopy(issue)
    _body(changed)[10]["inner"][0]["inner"][0]["inner"][1]["value"] = "11"
    with pytest.raises(ValueError, match="projection bound"):
        verify_xor_seam(changed, band, source)

    changed = copy.deepcopy(issue)
    selected = _body(changed)[12]["inner"][2]["inner"][3]["inner"][0]["inner"][0][
        "inner"
    ][0]
    selected["inner"][1], selected["inner"][2] = (
        selected["inner"][2],
        selected["inner"][1],
    )
    with pytest.raises(ValueError, match="seam arguments"):
        verify_xor_seam(changed, band, source)

    changed_band = copy.deepcopy(band)
    scan = _body(changed_band)[11]["inner"][-1]["inner"]
    scan[8]["inner"][0]["opcode"] = "!="
    with pytest.raises(ValueError, match="operator changed"):
        verify_xor_seam(issue, changed_band, source)

    changed_band = copy.deepcopy(band)
    _body(changed_band)[12]["inner"][0]["opcode"] = "+"
    with pytest.raises(ValueError, match="unresolved carry"):
        verify_xor_seam(issue, changed_band, source)

    changed_band = copy.deepcopy(band)
    loop = _body(changed_band)[15]["inner"][-1]["inner"]
    loop[4]["opcode"] = "+="
    with pytest.raises(ValueError, match="carry update"):
        verify_xor_seam(issue, changed_band, source)

    with pytest.raises(ValueError, match="qualification"):
        verify_xor_seam(
            issue,
            band,
            source.replace(b"octal_word::selected", b"wrong_word::selected"),
        )


def test_entry_capture_actual_declarations_and_mutations() -> None:
    import subprocess

    from devtools.clang_carry_compiler import select_xor_declaration
    from devtools.verification.clang_xor_seam import verify_xor_entry_capture
    from tests.support.native_cpp import require_clangxx, xor_source_constructors

    root = Path(__file__).resolve().parents[2]
    raw = subprocess.run(
        [
            require_clangxx(),
            "-std=c++20",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=xor_rational_query::issue",
            _QUERY,
        ],
        cwd=root,
        check=True,
        capture_output=True,
    ).stdout
    entry = {
        name: select_xor_declaration(raw, "FunctionDecl", name)
        for name in ("issue", "issue_root")
    }
    for name in ("max_band", "max_whole", "max_lower"):
        entry[name] = clang_ast(f"xor_rational_query::{name}", source=_QUERY, cwd=root)
    entry["set_whole"] = clang_ast(
        "xor_rational_query::Source::set_whole", source=_QUERY, cwd=root
    )
    entry.update(xor_source_constructors(root, _QUERY))
    verify_xor_entry_capture(entry)
    with pytest.raises(ValueError, match="expected one"):
        select_xor_declaration(raw, "FunctionDecl", "missing")
    changed = copy.deepcopy(entry)
    changed["max_band"]["inner"][0]["inner"][0]["value"] = "25"
    with pytest.raises(ValueError, match="constant changed"):
        verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    changed["issue_root"]["name"] = "issue"
    with pytest.raises(ValueError, match="declaration changed"):
        verify_xor_entry_capture(changed)

    changed = copy.deepcopy(entry)
    args = _body(changed["issue_root"])[-1]["inner"][0]["inner"]
    args[2], args[3] = args[3], args[2]
    with pytest.raises(ValueError, match="call argument changed"):
        verify_xor_entry_capture(changed)

    for slot in (4, 5):
        changed = copy.deepcopy(entry)
        ctor = _body(changed["issue_root"])[1]["inner"][0]["inner"][0]
        ctor["inner"][slot]["inner"][0]["referencedDecl"]["id"] = "foreign"
        with pytest.raises(ValueError, match="source input changed"):
            verify_xor_entry_capture(changed)

    for function, name, replacement in (
        ("issue", "max_band", "wrong_bound"),
        ("issue_root", "whole", "wrong_whole"),
    ):
        changed = copy.deepcopy(entry)
        pending = [_body(changed[function])[0]["inner"][0]]
        while pending:
            node = pending.pop()
            if (
                node.get("kind") == "DeclRefExpr"
                and node.get("referencedDecl", {}).get("name") == name
            ):
                node["referencedDecl"]["name"] = replacement
                break
            pending.extend(node.get("inner", []))
        else:
            raise AssertionError("missing entry guard control")
        with pytest.raises(ValueError, match="guard reference changed"):
            verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    loop = _body(changed["set_whole"])[1]
    loop["inner"][1]["inner"][1]["opcode"] = "*="
    with pytest.raises(ValueError, match="division changed"):
        verify_xor_entry_capture(changed)

    changed = copy.deepcopy(entry)
    pending = [_body(changed["issue_root"])[0]["inner"][0]]
    while pending:
        node = pending.pop()
        if node.get("kind") == "IntegerLiteral" and node.get("value") == "20":
            node["value"] = "21"
            break
        pending.extend(node.get("inner", []))
    else:
        raise AssertionError("missing high bound control")
    with pytest.raises(ValueError, match="entry guard changed"):
        verify_xor_entry_capture(changed)

    changed = copy.deepcopy(entry)
    init = next(
        x
        for x in changed["rational_ctor"]["inner"]
        if x.get("anyInit", {}).get("name") == "whole_value_"
    )
    init["inner"][0]["opcode"] = "%"
    with pytest.raises(ValueError, match="operator changed"):
        verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    init = next(
        x
        for x in changed["root_ctor"]["inner"]
        if x.get("anyInit", {}).get("name") == "width_"
    )
    init["inner"][0]["inner"][0]["kind"] = "IntegerLiteral"
    with pytest.raises(ValueError, match="initial width changed"):
        verify_xor_entry_capture(changed)

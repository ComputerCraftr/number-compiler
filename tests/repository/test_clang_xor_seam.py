"""The production XOR join refuses changed guard order and seam wiring."""

import copy
import json
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.clang_carry_compiler import select_xor_query_namespace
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
    namespace = clang_ast("xor_rational_query", source=_QUERY, cwd=root)
    seam = select_xor_query_namespace(json.dumps(namespace).encode())[1]
    stream = json.dumps(namespace).encode()
    unrelated = b'{"kind":"FunctionDecl","name":"xor_rational_query_action"}'
    assert select_xor_query_namespace(stream + b"\n" + unrelated)[1] == seam
    with pytest.raises(ValueError, match="expected one"):
        select_xor_query_namespace(stream + b"\n" + stream)
    bad_namespace = copy.deepcopy(namespace)
    record = next(
        node
        for node in bad_namespace["inner"]
        if node.get("kind") == "CXXRecordDecl" and node.get("name") == "Source"
    )
    target = next(
        node for node in record["inner"] if node.get("name") == "resolve_inlet"
    )
    target["loc"]["file"] = "/foreign/source.hpp"
    with pytest.raises(ValueError, match="outside namespace"):
        select_xor_query_namespace(json.dumps(bad_namespace).encode())
    bad_namespace = copy.deepcopy(namespace)
    record = next(
        node
        for node in bad_namespace["inner"]
        if node.get("kind") == "CXXRecordDecl" and node.get("name") == "Source"
    )
    target = next(
        node for node in record["inner"] if node.get("name") == "select_output"
    )
    target["loc"]["offset"] = -1
    with pytest.raises(ValueError, match="outside namespace"):
        select_xor_query_namespace(json.dumps(bad_namespace).encode())

    def verify(value: dict[str, Any], text: bytes = source) -> None:
        verify_xor_seam(
            value["issue"],
            value["band"],
            text,
            resolve=value["resolve"],
            selected=value["selected"],
            populate=value["populate"],
            projection=value["projection"],
            query_type=value["query_type"],
            band_type=value["band_type"],
            read_state=value["read_state"],
            multiplier_field=value["multiplier_field"],
        )

    verify(seam)
    for index in (16, 17):
        changed = copy.deepcopy(seam)
        _body(changed["issue"])[index]["inner"][1]["inner"][0]["name"] = "width"
        with pytest.raises(ValueError, match="counter assignment"):
            verify(changed)
    changed = copy.deepcopy(seam)
    statements = _body(changed["issue"])
    statements[16], statements[17] = statements[17], statements[16]
    with pytest.raises(ValueError, match="counter assignment"):
        verify(changed)
    for mutation in ("inverted", "narrowed", "signed", "wrong-port"):
        changed = copy.deepcopy(seam)
        comparison = _body(changed["issue"])[13]["inner"][2]["inner"][5]["inner"][0]
        if mutation == "inverted":
            comparison["opcode"] = "=="
        elif mutation == "narrowed":
            _narrow(comparison)
        elif mutation == "signed":
            comparison["inner"][1]["type"]["qualType"] = "int"
        else:
            comparison["inner"][1]["inner"][0]["name"] = "outlet"
        with pytest.raises(ValueError):
            verify(changed)
    changed = copy.deepcopy(seam)
    branch = _body(changed["issue"])[13]["inner"][2]["inner"]
    branch[5], branch[6] = branch[6], branch[5]
    with pytest.raises(ValueError, match="order"):
        verify(changed)
    changed = copy.deepcopy(seam)
    changed["projection"]["inner"][0]["value"] = "11"
    with pytest.raises(ValueError, match="projection"):
        verify(changed)
    changed = copy.deepcopy(seam)
    row = _body(changed["issue"])[13]["inner"][2]["inner"][4]
    call = row["inner"][0]["inner"][0]["inner"][0]
    call["inner"][1], call["inner"][2] = call["inner"][2], call["inner"][1]
    with pytest.raises(ValueError, match="arguments"):
        verify(changed)
    changed = copy.deepcopy(seam)
    pending = [changed["resolve"]]
    while pending:
        member = pending.pop()
        if member.get("kind") == "MemberExpr" and member.get("name") == "multiplier_":
            break
        pending.extend(member.get("inner", []))
    else:
        pytest.fail("missing multiplier in resolve_inlet")
    member["referencedMemberDecl"] = "foreign"
    with pytest.raises(ValueError, match="multiplier"):
        verify(changed)
    changed = copy.deepcopy(seam)
    _body(changed["resolve"])[6]["inner"][-1]["inner"][8]["inner"][0]["opcode"] = "!="
    with pytest.raises(ValueError):
        verify(changed)
    changed = copy.deepcopy(seam)
    _body(changed["resolve"])[7]["inner"][0]["inner"][0]["referencedDecl"]["id"] = (
        "foreign"
    )
    with pytest.raises(ValueError, match="unresolved"):
        verify(changed)
    changed = copy.deepcopy(seam)
    loop = _body(changed["selected"])[1]["inner"][-1]["inner"]
    loop[5]["opcode"] = "+="
    with pytest.raises(ValueError, match="carry update"):
        verify(changed)
    changed = copy.deepcopy(seam)
    _body(changed["band"])[9]["inner"][0]["inner"][0]["inner"][0]["inner"][0][
        "referencedMemberDecl"
    ] = "foreign"
    with pytest.raises(ValueError, match="helper target"):
        verify(changed)
    changed = copy.deepcopy(seam)
    _body(changed["issue"])[1]["inner"][0]["inner"][0]["inner"][0][
        "referencedMemberDecl"
    ] = "foreign"
    with pytest.raises(ValueError, match="band call"):
        verify(changed)
    changed = copy.deepcopy(seam)
    constructor = _body(changed["issue"])[0]["inner"][0]["inner"][0]
    constructor["ctorType"]["qualType"] = "void (SourceQuery &)"
    with pytest.raises(ValueError, match="request source"):
        verify(changed)
    changed = copy.deepcopy(seam)
    _body(changed["resolve"])[6]["inner"][-1]["inner"][6]["range"]["begin"][
        "expansionLoc"
    ] = {"offset": 0}
    with pytest.raises(ValueError, match="macro expansion"):
        verify(changed)
    changed = copy.deepcopy(seam)
    binding = _body(changed["issue"])[0]["inner"][0]["inner"][1]["inner"][0]
    binding["referencedMemberDecl"] = "foreign"
    with pytest.raises(ValueError, match="request field"):
        verify(changed)
    changed = copy.deepcopy(seam)
    request = _body(changed["issue"])[1]["inner"][0]["inner"][0]["inner"][1]
    request["inner"][0]["value"] = "1"
    with pytest.raises(ValueError, match="coordinates"):
        verify(changed)
    changed = copy.deepcopy(seam)
    width = _body(changed["issue"])[3]["inner"][0]["inner"][0]["inner"][1]["inner"][0]
    width["inner"][0]["type"]["qualType"] = "short"
    with pytest.raises(ValueError, match="coordinates"):
        verify(changed)
    with pytest.raises(ValueError, match="qualification"):
        verify(seam, source.replace(b"octal_word::selected", b"wrong_word::selected"))


def test_entry_capture_actual_declarations_and_mutations() -> None:
    from devtools.clang_carry_compiler import (
        select_xor_declaration,
    )
    from devtools.verification.clang_xor_entry import verify_xor_entry_capture
    from tests.support.native_cpp import xor_entry_capture

    root = Path(__file__).resolve().parents[2]
    raw, entry = xor_entry_capture(root, _QUERY)
    verify_xor_entry_capture(entry)
    namespace = json.loads(raw)
    selected = next(
        node
        for node in namespace["inner"]
        if node.get("kind") == "FunctionDecl" and node.get("name") == "issue"
    )
    selected["loc"]["file"] = "/tmp/foreign.hpp"
    with pytest.raises(ValueError, match="outside namespace"):
        select_xor_query_namespace(json.dumps(namespace).encode())
    namespace = json.loads(raw)
    selected = next(
        node
        for node in namespace["inner"]
        if node.get("kind") == "FunctionDecl" and node.get("name") == "issue"
    )
    selected["loc"]["offset"] = namespace["range"]["end"]["offset"] + 1
    with pytest.raises(ValueError, match="outside namespace"):
        select_xor_query_namespace(json.dumps(namespace).encode())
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
    args[2]["inner"][0], args[2]["inner"][1] = (
        args[2]["inner"][1],
        args[2]["inner"][0],
    )
    with pytest.raises(ValueError, match="call argument changed"):
        verify_xor_entry_capture(changed)

    for slot in (4, 5):
        changed = copy.deepcopy(entry)
        ctor = _body(changed["issue_root"])[1]["inner"][0]["inner"][0]
        ctor["inner"][0]["inner"][0]["inner"][slot]["inner"][0]["referencedDecl"][
            "id"
        ] = "foreign"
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
    changed["selected_word_digits"]["inner"][0]["value"] = "21"
    with pytest.raises(ValueError, match="constant changed"):
        verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    pending = [_body(changed["issue_root"])[0]["inner"][0]]
    while pending:
        node = pending.pop()
        if (
            node.get("kind") == "DeclRefExpr"
            and node.get("referencedDecl", {}).get("name") == "selected_word_digits"
        ):
            node["referencedDecl"]["id"] = "foreign"
            break
        pending.extend(node.get("inner", []))
    else:
        raise AssertionError("missing constant identity control")
    with pytest.raises(ValueError, match="guard reference changed"):
        verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    fields = [
        node
        for node in changed["SourceQuery"]["inner"]
        if node.get("kind") == "FieldDecl"
    ]
    fields[0]["name"], fields[1]["name"] = fields[1]["name"], fields[0]["name"]
    with pytest.raises(ValueError, match="aggregate fields changed"):
        verify_xor_entry_capture(changed)
    changed = copy.deepcopy(entry)
    init = next(
        node
        for node in changed["root_ctor"]["inner"]
        if node.get("anyInit", {}).get("name") == "root_refine_"
    )
    init["inner"][0]["inner"][0]["referencedMemberDecl"] = "foreign"
    with pytest.raises(ValueError, match="initializer input changed"):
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

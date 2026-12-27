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

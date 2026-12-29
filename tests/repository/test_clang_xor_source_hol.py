"""The XOR loop projection only renders from the checked typed source."""

import copy
import hashlib
from pathlib import Path
from typing import Any

import pytest

from devtools.verification import clang_xor_source_hol as source_hol
from devtools.verification.clang_xor_source_hol import render_xor_whole_theory
from tests.support.native_cpp import xor_entry_capture

_QUERY = "src/number_compiler/kernels/native_reverse/xor_rational_query.hpp"
_TEMPLATE = "devtools/verification/XOR_Imported_Whole_Loop.thy.in"


def test_whole_loop_renderer_uses_checked_ast() -> None:
    root = Path(__file__).resolve().parents[2]
    _, entry = xor_entry_capture(root, _QUERY)
    template = (root / _TEMPLATE).read_text()
    result = render_xor_whole_theory(template, entry)
    assert "whole div 8" in result and "whole mod 8" in result
    assert "whole \\<noteq> 0" in result and "@XOR_" not in result
    changed = copy.deepcopy(entry)
    loop = changed["set_whole"]["inner"][-1]["inner"][1]
    loop["inner"][1]["inner"][1]["opcode"] = "*="
    with pytest.raises(ValueError, match="division changed"):
        render_xor_whole_theory(template, changed)

    changed = copy.deepcopy(entry)
    changed["max_whole"]["inner"][0]["inner"][0]["value"] = "6"
    with pytest.raises(ValueError, match="constant changed"):
        render_xor_whole_theory(template, changed)
    changed = copy.deepcopy(entry)
    changed["octal_radix"]["inner"][0]["value"] = "9"
    with pytest.raises(ValueError, match="constant changed"):
        render_xor_whole_theory(template, changed)
    with pytest.raises(ValueError, match="template"):
        render_xor_whole_theory(template.replace("@XOR_WHOLE_DIGIT@", "0"), entry)

    proposal: dict[str, Any] = {
        "source_commit": "a" * 40,
        "xor_binding": {
            "entry_ast": entry,
            "whole_theory_sha256": hashlib.sha256(result.encode()).hexdigest(),
        },
    }

    def authenticate(*args: object, **kwargs: object) -> str:
        return "checked"

    def source_bytes(*args: object) -> bytes:
        return template.encode()

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(source_hol, "authenticated_octal_word_theory", authenticate)
        patch.setattr(source_hol, "git_source_bytes", source_bytes)
        assert (
            source_hol.authenticated_xor_whole_theory(
                proposal, root, root / "placeholder.whl", expected_sha256="receipt"
            )
            == result
        )
        proposal["xor_binding"]["whole_theory_sha256"] = "0" * 64
        with pytest.raises(ValueError, match="digest differs"):
            source_hol.authenticated_xor_whole_theory(
                proposal, root, root / "placeholder.whl", expected_sha256="receipt"
            )

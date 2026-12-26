"""Emit typed selected-caller guard terms from an authenticated Clang capture.

This is a source-derived model, not a proof of compiler or CPython semantics.
"""

import hashlib
from pathlib import Path
from typing import Any, cast

from devtools.verification.clang_carry_join import git_source_bytes
from devtools.verification.clang_xor_caller_ast import elaborate_xor_caller_guards
from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row_extent
from devtools.verification.clang_xor_word_hol import authenticated_octal_word_theory

XOR_CALLER_TEMPLATE = Path(
    "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Caller.thy.in"
)
_MARKERS = (
    "@XOR_CALLER_BITS@",
    "@XOR_CALLER_MASK@",
    "@XOR_GEOMETRY_FAILURE@",
    "@XOR_EXTENT_FAILURE@",
    "@XOR_SELECTED_FAILURE@",
    "@XOR_WORD_EXTENT@",
)


def render_xor_caller_theory(
    template: str, caller: dict[str, Any], row: dict[str, Any]
) -> str:
    """Fill caller terms only after checking the typed caller and row."""
    terms = (
        *elaborate_xor_caller_guards(caller, row),
        elaborate_octal_one_row_extent(row),
    )
    for marker, term in zip(_MARKERS, terms, strict=True):
        if template.count(marker) != 1:
            raise ValueError("XOR caller template requires each marker once")
        template = template.replace(marker, term)
    return template


def authenticated_xor_caller_theory(
    proposal: dict[str, Any], repo: Path, wheel: Path, *, expected_sha256: str
) -> str:
    """Bind caller terms to the same authenticated source, row, and wheel."""
    authenticated_octal_word_theory(
        proposal, repo, wheel, expected_sha256=expected_sha256
    )
    raw_binding: object = proposal.get("xor_binding")
    if not isinstance(raw_binding, dict):
        raise ValueError("missing XOR caller binding")
    binding = cast(dict[str, Any], raw_binding)
    caller: object = binding.get("caller_ast")
    row: object = binding.get("ast")
    if not isinstance(caller, dict) or not isinstance(row, dict):
        raise ValueError("missing XOR caller capture")
    template = (repo / XOR_CALLER_TEMPLATE).read_bytes()
    if template != git_source_bytes(
        repo, "show", f"{proposal['source_commit']}:{XOR_CALLER_TEMPLATE.as_posix()}"
    ):
        raise ValueError("XOR caller template changed")
    theory = render_xor_caller_theory(
        template.decode(), cast(dict[str, Any], caller), cast(dict[str, Any], row)
    )
    if hashlib.sha256(theory.encode()).hexdigest() != binding.get(
        "caller_theory_sha256"
    ):
        raise ValueError("XOR caller theory digest differs from authenticated join")
    return theory

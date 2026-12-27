"""Elaborate the captured XOR whole-digit loop into a bounded HOL projection.

The projection describes selected source operations; it is not a compiler
correctness proof or a semantics for unrelated native operations.
"""

import hashlib
from pathlib import Path
from typing import Any, cast

from devtools.verification.clang_carry_ast import ast_children
from devtools.verification.clang_carry_join import git_source_bytes
from devtools.verification.clang_xor_seam import verify_xor_entry_capture
from devtools.verification.clang_xor_word_hol import authenticated_octal_word_theory

XOR_WHOLE_TEMPLATE = Path("devtools/verification/XOR_Imported_Whole_Loop.thy.in")


def render_xor_whole_theory(template: str, entry: dict[str, Any]) -> str:
    """Render the checked loop radix and array capacity from actual AST nodes."""
    verify_xor_entry_capture(entry)
    body = next(
        x for x in ast_children(entry["set_whole"]) if x.get("kind") == "CompoundStmt"
    )
    loop = ast_children(body)[1]
    actions = ast_children(ast_children(loop)[1])
    guard = ast_children(loop)[0]
    guard_args = ast_children(guard)
    store = ast_children(actions[0])[1]
    digit_cast = ast_children(ast_children(store)[0])[0]
    digit_args = ast_children(digit_cast)
    division = ast_children(actions[1])
    divisor = division[1]
    size = ast_children(ast_children(entry["max_whole"])[0])[0]
    literal_nodes = (guard_args[1], digit_args[1], divisor, size)
    literals = [node.get("value") for node in literal_nodes]
    if any(not isinstance(value, str) or not value.isdecimal() for value in literals):
        raise ValueError("invalid XOR whole-loop AST literal")
    if (
        guard.get("opcode") != "!="
        or digit_cast.get("opcode") != "%"
        or actions[1].get("opcode") != "/="
    ):
        raise ValueError("unsupported XOR whole-loop operator")
    zero, digit_radix, divisor_value, capacity = literals
    terms = (
        divisor_value,
        capacity,
        f"whole \\<noteq> {zero}",
        f"whole div {divisor_value}",
        f"whole mod {digit_radix}",
    )
    markers = (
        "@XOR_WHOLE_RADIX@",
        "@XOR_WHOLE_CAPACITY@",
        "@XOR_WHOLE_GUARD@",
        "@XOR_WHOLE_UPDATE@",
        "@XOR_WHOLE_DIGIT@",
    )
    for marker, term in zip(markers, terms, strict=True):
        if template.count(marker) != 1 or not isinstance(term, str):
            raise ValueError("invalid XOR whole-loop template or term")
        template = template.replace(marker, term)
    return template


def authenticated_xor_whole_theory(
    proposal: dict[str, Any], repo: Path, wheel: Path, *, expected_sha256: str
) -> str:
    """Reconstruct the projection from the authenticated same-build entry AST."""
    authenticated_octal_word_theory(
        proposal, repo, wheel, expected_sha256=expected_sha256
    )
    raw_binding: object = proposal.get("xor_binding")
    if not isinstance(raw_binding, dict):
        raise ValueError("missing XOR whole-loop binding")
    binding = cast(dict[str, Any], raw_binding)
    raw_entry: object = binding.get("entry_ast")
    if not isinstance(raw_entry, dict):
        raise ValueError("missing XOR whole-loop entry capture")
    template = (repo / XOR_WHOLE_TEMPLATE).read_bytes()
    if template != git_source_bytes(
        repo, "show", f"{proposal['source_commit']}:{XOR_WHOLE_TEMPLATE.as_posix()}"
    ):
        raise ValueError("XOR whole-loop template changed")
    theory = render_xor_whole_theory(template.decode(), cast(dict[str, Any], raw_entry))
    if hashlib.sha256(theory.encode()).hexdigest() != binding.get(
        "whole_theory_sha256"
    ):
        raise ValueError("XOR whole-loop theory digest differs from authenticated join")
    return theory

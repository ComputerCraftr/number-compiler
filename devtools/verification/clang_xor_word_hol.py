"""Render a narrow selected-row theory from an already verified typed AST.

This renderer does not authenticate a compiler capture, build, object, wheel,
caller or Python source. A separate source-linked join must provide that gate.
"""

from typing import Any

from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row

_DIGITS = "@XOR_WORD_DIGITS@"
_OUTLET = "@XOR_WORD_OUTLET@"


def render_octal_word_theory(template: str, tree: dict[str, Any]) -> str:
    """Fill each template marker from the actual typed one-row expression."""
    if template.count(_DIGITS) != 1 or template.count(_OUTLET) != 1:
        raise ValueError("XOR template requires exactly one marker per expression")
    digits, outlet = elaborate_octal_one_row(tree)
    return template.replace(_DIGITS, digits).replace(_OUTLET, outlet)

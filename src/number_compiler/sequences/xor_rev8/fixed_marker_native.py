"""Optional native response for an already sourced fixed-marker band."""

import os


def native_marker_response(
    pairs: list[tuple[int, int]], multiplier: int, incoming: int
) -> list[int] | None:
    """Evaluate one complete native word; caller checks the complete witness."""
    if (
        os.environ.get("NUMBER_COMPILER_REV8_WORD_RAM") != "1"
        or not 8 <= len(pairs) <= 20
    ):
        return None
    from number_compiler.arithmetic.carry.octal_spatial_action import (
        octal_selected_kernel,
        octal_word_kernel,
    )
    from number_compiler.arithmetic.carry.octal_word import (
        octal_word_selected_response,
        octal_word_single_native_response,
    )

    selected = octal_selected_kernel()
    kernel = octal_word_kernel() if selected is None else None
    if selected is None and kernel is None:
        return None
    source = tuple(left for left, _ in pairs)
    reflected = tuple(right for _, right in pairs)
    if selected is not None:
        digits, _, _ = octal_word_single_native_response(
            selected, source, reflected, multiplier, incoming
        )
    else:
        assert kernel is not None
        digits, _, _ = octal_word_selected_response(
            kernel, source, reflected, multiplier, incoming
        )
    return list(digits)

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
    from number_compiler.arithmetic.carry.octal_spatial_action import octal_word_kernel

    kernel = octal_word_kernel()
    if kernel is None:
        return None
    from number_compiler.arithmetic.carry.octal_word import octal_word_response

    rows = octal_word_response(
        kernel,
        tuple(left for left, _ in pairs),
        tuple(right for _, right in pairs),
        multiplier,
    )
    digits, _, _ = rows[incoming]
    return list(digits)

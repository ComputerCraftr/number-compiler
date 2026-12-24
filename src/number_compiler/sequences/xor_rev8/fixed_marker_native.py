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
    from number_compiler.arithmetic.carry.octal_spatial_action import _word_kernel

    kernel = _word_kernel()
    if kernel is None:
        return None
    source = sum(left << (3 * i) for i, (left, _) in enumerate(pairs))
    reflected = sum(right << (3 * i) for i, (_, right) in enumerate(pairs))
    rows = kernel(source, reflected, len(pairs), multiplier)
    if len(rows) != multiplier:
        raise RuntimeError("invalid native fixed-marker response")
    for digits, outlet, extent in rows:
        if (
            type(digits) is not int
            or type(outlet) is not int
            or type(extent) is not int
            or not 0 <= digits < 1 << (3 * len(pairs))
            or not 0 <= outlet < multiplier
            or extent != (digits.bit_length() + 2) // 3
        ):
            raise RuntimeError("invalid native fixed-marker response")
    digits, _, _ = rows[incoming]
    return [(digits >> (3 * i)) & 7 for i in range(len(pairs))]

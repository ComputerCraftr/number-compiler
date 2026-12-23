"""Native periodic H actions for already admitted finite inlets."""

from __future__ import annotations

import os
from collections.abc import Callable
from typing import cast


def periodic_kernels(
    multiplier: int,
) -> (
    tuple[
        Callable[[bytes, int], tuple[bytes, int, int]],
        Callable[[bytes, bytes, int], tuple[bytes, bytes]],
    ]
    | None
):
    if (
        multiplier not in (2, 5)
        or os.environ.get("NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE") != "1"
    ):
        return None
    if (
        multiplier == 5
        and os.environ.get("NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5") != "1"
    ):
        return None
    from number_compiler.kernels import (
        native_reverse_enabled,
        reflected_multiply_module,
    )

    if not native_reverse_enabled():
        return None
    module = reflected_multiply_module()
    batch = getattr(module, "periodic_h_batch", None)
    edges = getattr(module, "periodic_h_edges", None)
    if not callable(batch) or not callable(edges):
        return None

    def advance_ring(word: bytes, steps: int) -> tuple[bytes, int, int]:
        result = cast(tuple[bytes, int, int], batch(word, multiplier, steps))
        return result

    def advance_edges(left: bytes, right: bytes, steps: int) -> tuple[bytes, bytes]:
        result = cast(tuple[bytes, bytes], edges(left, right, multiplier, steps))
        return result

    return advance_ring, advance_edges


def periodic_cell_parts(cells: tuple[int, ...]) -> tuple[int, int, int] | None:
    """Check the finite source, including both exceptional boundary fringes."""
    size = len(cells)
    if size < 128:
        return None
    comparisons_left = 4 * size
    for period in range(1, min(16, size // 4) + 1):
        for total_fringe in range(5):
            for left in range(min(2, total_fringe) + 1):
                right = total_fringe - left
                if right > 2:
                    continue
                length = size - left - right
                if length < 4 * period or length % period:
                    continue
                for index in range(left + period, size - right):
                    if comparisons_left == 0:
                        return None
                    comparisons_left -= 1
                    if cells[index] != cells[left + (index - left) % period]:
                        break
                else:
                    return left, right, period
    return None

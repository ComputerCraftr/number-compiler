"""Native periodic H actions for already admitted finite inlets."""

from __future__ import annotations

import os
from collections.abc import Callable
from typing import cast


def automatic_five_periodic_requested(multiplier: int, *, auto: bool) -> bool:
    """Identify the unset-flag default without changing explicit opt-in."""
    return (
        auto
        and multiplier == 5
        and all(
            os.environ.get(key) is None
            for key in (
                "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE",
                "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5",
                "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
                "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
            )
        )
    )


def periodic_kernels(
    multiplier: int,
    *,
    auto: bool = False,
) -> (
    tuple[
        Callable[[bytes, int], tuple[bytes, int, int]],
        Callable[[bytes, bytes, int], tuple[bytes, bytes]],
    ]
    | None
):
    periodic = os.environ.get("NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE")
    five = os.environ.get("NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5")
    reverse = os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE")
    explicit = periodic == "1" and (multiplier != 5 or five == "1") and reverse == "1"
    automatic = automatic_five_periodic_requested(multiplier, auto=auto)
    if multiplier not in (2, 5) or not (explicit or automatic):
        return None
    from number_compiler.kernels import reflected_multiply_module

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


def periodic_rotor_kernel(multiplier: int) -> Callable[..., object] | None:
    """Resolve the explicitly requested source-bound rotor splice."""
    if os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR") != "1":
        return None
    from number_compiler.kernels import reflected_multiply_module

    kernel = getattr(reflected_multiply_module(), "periodic_rotor_splice", None)
    if not callable(kernel):
        return None

    def splice(
        left: bytes,
        right: bytes,
        word: bytes,
        span: int,
        right_phase: int | None = None,
    ) -> object:
        if right_phase is None:
            return kernel(left, right, word, multiplier, span)
        return kernel(left, right, word, multiplier, span, right_phase)

    return splice


def periodic_cell_parts(
    cells: tuple[int, ...], *, comparisons: list[int] | None = None
) -> tuple[int, int, int] | None:
    """Check the finite source, including both exceptional boundary fringes."""
    size = len(cells)
    if size < 128:
        if comparisons is not None:
            comparisons.append(0)
        return None
    comparisons_left = 4 * size

    def finish(result: tuple[int, int, int] | None) -> tuple[int, int, int] | None:
        if comparisons is not None:
            comparisons.append(4 * size - comparisons_left)
        return result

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
                        return finish(None)
                    comparisons_left -= 1
                    if cells[index] != cells[left + (index - left) % period]:
                        break
                else:
                    return finish((left, right, period))
    return finish(None)


def padded_h_workload(seed: int, steps: int, max_state_bits: int) -> bool:
    """Select the measured wide-source domain within a conservative width bound."""
    bits = seed.bit_length()
    if bits < 425 or not 256 <= steps <= 4096:
        return False
    width_bound = (bits * 30103 + 99999) // 100000
    return (3322 * (width_bound + steps + 1) + 999) // 1000 <= max_state_bits


def measured_five_ring_default(seed: int, steps: int, multiplier: int) -> bool:
    """Restrict the proposed default to the measured wide Darwin workload."""
    import platform
    import sys

    return (
        multiplier == 5
        and 1793 <= steps <= 2049
        and seed.bit_length() >= 400_000
        and sys.platform == "darwin"
        and platform.machine().lower() in {"arm64", "aarch64"}
    )

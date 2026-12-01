"""Two-sided decimal word action for one reflected doubling tick."""

from __future__ import annotations


class _CarryDFA:
    start = 0

    @staticmethod
    def step(state: int, symbol: int) -> int | None:
        if state not in (0, 1) or not 0 <= symbol <= 9:
            return None
        return (2 * symbol + state) // 10


class _SuffixNonzeroDFA:
    start = 0

    @staticmethod
    def step(state: int, symbol: int) -> int | None:
        if state not in (0, 1) or not 0 <= symbol <= 9:
            return None
        return int(bool(state or symbol))


class DoubleReverseMachine:
    """Two-sided word law: forward carry and a trailing-zero suffix flag."""

    __slots__ = ("left", "right")

    def __init__(self) -> None:
        self.left = _CarryDFA()
        self.right = _SuffixNonzeroDFA()

    @staticmethod
    def emit(
        carry: int, symbol: int, suffix_has_nonzero: int
    ) -> tuple[int, ...] | None:
        if (
            carry not in (0, 1)
            or not 0 <= symbol <= 9
            or suffix_has_nonzero not in (0, 1)
        ):
            return None
        if symbol == 0 and suffix_has_nonzero == 0:
            # The corresponding high zero of the reversed numeral is omitted.
            # If a carry reaches it, this zero emits that final leading digit.
            return (1,) if carry else ()
        return ((2 * symbol + carry) % 10,)

"""Shared lightweight integer prefix-safety action."""

from __future__ import annotations

from dataclasses import dataclass


def compose_prefix_safety_values(
    before_delta: int, before_minimum: int, after_delta: int, after_minimum: int
) -> tuple[int, int]:
    """Chronological ALL/min composition of already admitted integer summaries.

    Value-level kernel for both PrefixSafety and ledger-owned support records;
    callers retain their own admission checks and resource accounting.
    """
    return before_delta + after_delta, min(before_minimum, before_delta + after_minimum)


@dataclass(frozen=True, slots=True)
class PrefixSafety:
    """Integer specialization of the ALL/min affine safety transformer.

    Input balance b is safe iff b + minimum >= 0; its endpoint is b + delta.
    This is a consumer of an admitted action, never source admission itself.
    """

    delta: int = 0
    minimum: int = 0

    def __post_init__(self) -> None:
        if type(self.delta) is not int or type(self.minimum) is not int:
            raise TypeError("prefix safety requires exact integers")
        if self.minimum > min(0, self.delta):
            raise ValueError("prefix safety must include initial and final balance")

    def then(self, after: PrefixSafety) -> PrefixSafety:
        if type(after) is not PrefixSafety:
            raise TypeError("prefix safety requires another prefix transformer")
        return PrefixSafety(
            *compose_prefix_safety_values(
                self.delta, self.minimum, after.delta, after.minimum
            )
        )

    def repeat(self, copies: int) -> PrefixSafety:
        if type(copies) is not int or copies < 0:
            raise ValueError("prefix safety repetition requires a natural count")
        if copies == 0:
            return PrefixSafety()
        return PrefixSafety(
            copies * self.delta,
            self.minimum + min(0, (copies - 1) * self.delta),
        )

    def first_failing_copy(self, balance: int, copies: int) -> int | None:
        """Zero-based failing repetition, without scanning safe copies."""
        if type(balance) is not int or type(copies) is not int or copies < 0:
            raise ValueError("invalid prefix safety repetition demand")
        if copies == 0:
            return None
        slack = balance + self.minimum
        if slack < 0:
            return 0
        if self.delta >= 0:
            return None
        index = slack // (-self.delta) + 1
        return index if index < copies else None

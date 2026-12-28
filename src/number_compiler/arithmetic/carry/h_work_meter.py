"""Incremental logical work budget for source-bound H actions."""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded


@dataclass(slots=True)
class HWorkMeter:
    """Debit each admitted unit before work; retain spent units on refusal."""

    limit: int
    used: int = 0

    def __post_init__(self) -> None:
        if type(self.limit) is not int or self.limit < 0 or self.used != 0:
            raise ValueError("H work meter needs a nonnegative fresh budget")

    def charge(self, amount: int = 1) -> None:
        if type(amount) is not int or amount < 0:
            raise ValueError("H work charge must be a nonnegative integer")
        if amount > self.limit - self.used:
            raise BlockContextBudgetExceeded("H source work budget exhausted")
        self.used += amount

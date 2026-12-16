"""Shared refusal diagnostics for the ordered prime source."""

from number_compiler.resources.budget_exhausted import BudgetExhausted


class PrimeLimit(BudgetExhausted):
    """A configured prime resource was exhausted during evaluation."""

    def __init__(self, resource: str) -> None:
        option = "work" if resource == "work" else resource + "s"
        super().__init__(f"prime {resource} budget exceeded (--max-prime-{option})")

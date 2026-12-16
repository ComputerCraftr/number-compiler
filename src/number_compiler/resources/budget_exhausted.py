"""Typed refusal when an otherwise valid request exhausts a resource limit."""


class BudgetExhausted(ValueError):
    """The requested calculation could not be completed within its budget."""

    output_format: str | None = None

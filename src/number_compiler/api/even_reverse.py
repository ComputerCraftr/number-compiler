"""Exact budgeted API for ordinary reversal in an even radix."""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.sequences.even_reverse.core import nth


@dataclass(frozen=True, slots=True)
class EvenReverseQuery:
    """Specify physical ticks and exact resource bounds for a divisor family."""

    seed: int
    index: int
    radix: int
    multiplier: int
    max_steps: int = 4096
    max_bits: int = 4096
    max_scratch_nodes: int = 4096

    def __post_init__(self) -> None:
        require_integer(self.seed, "seed", 0)
        require_integer(self.index, "index", 0)
        require_integer(self.radix, "radix", 4)
        require_integer(self.multiplier, "multiplier", 2)
        require_integer(self.max_steps, "max steps", 0)
        require_integer(self.max_bits, "max bits", 1)
        require_integer(self.max_scratch_nodes, "max scratch nodes", 0)
        if self.radix % 2 or self.radix % self.multiplier:
            raise ValueError("radix must be even and divisible by the multiplier")

    def value(self) -> int:
        """Evaluate the query without creating a persistent cache owner."""
        return nth(
            self.seed,
            self.index,
            self.radix,
            self.multiplier,
            max_steps=self.max_steps,
            max_bits=self.max_bits,
            max_scratch_nodes=self.max_scratch_nodes,
        )

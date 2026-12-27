"""Readouts for the two binary periodic approximation laws."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.backward_source import BackwardSource
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.morphism_core import AffineCocycle
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.certified_real import AffineRoot
    from number_compiler.sequences.double_reverse.radix_window import RootSeed


@dataclass(frozen=True, slots=True)
class MarkedReverseAction:
    """The initial and first zero-padded values coincide but have different ticks."""

    seed: Fraction | RootSeed | AffineRoot
    base: int
    backward_source: BackwardSource
    tick: int

    def __post_init__(self) -> None:
        require_integer(self.base, "marked source base", 2, 2)
        require_integer(self.tick, "marked source tick", 0, 2)
        if (
            type(self.backward_source) is not BackwardSource
            or self.backward_source is BackwardSource.INVERSE_RESIDUE
        ):
            raise ValueError("expected an explicit binary backward source")

    @property
    def action(self) -> AffineCocycle[int]:
        if not self.tick:
            return AffineCocycle(1, 0)
        if self.backward_source is BackwardSource.COMPLEMENT_REFLECTED:
            return AffineCocycle(-1, 4) if self.tick == 1 else AffineCocycle(3, 0)
        return AffineCocycle(1, 0) if self.tick == 1 else AffineCocycle(2, -1)

    def source(self) -> tuple[Fraction | AffineRoot, bool]:
        from number_compiler.arithmetic.fields.certified_real import AffineRoot
        from number_compiler.sequences.double_reverse.radix_window import RootSeed

        if isinstance(self.seed, RootSeed) and self.seed.degree == 2:
            return self.seed.radicand, True
        if isinstance(self.seed, (Fraction, AffineRoot)):
            return self.seed, False
        raise ValueError(
            "binary backward source requires an exact rational or quadratic root"
        )

    def source_label(self) -> str:
        from number_compiler.arithmetic.fields.certified_real import (
            AffineRoot,
            golden_ratio,
        )

        source, radical = self.source()
        if isinstance(source, AffineRoot):
            if source == golden_ratio():
                return "phi"
            return f"({source.a}+{source.b}*sqrt({source.c}))/{source.d}"
        return f"sqrt({source})" if radical else str(source)

    def band(
        self,
        start: int,
        count: int,
        *,
        max_steps: int,
        max_state_bits: int,
        max_work: int,
    ) -> tuple[int, ...]:
        from number_compiler.arithmetic.fields.certified_real import (
            signed_affine_binary_band,
        )

        if self.tick > require_integer(max_steps, "maximum steps", 0):
            raise BudgetExhausted("marked source tick exceeds --max-steps")
        source, radical = self.source()
        action = self.action
        return signed_affine_binary_band(
            source,
            action.multiplier,
            action.addend,
            start,
            count,
            max_state_bits=max_state_bits,
            max_work=max_work,
            quadratic_radicand=radical,
        )

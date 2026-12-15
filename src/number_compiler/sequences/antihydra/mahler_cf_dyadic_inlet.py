"""Source phases of a settled, padded decimal power-of-five band."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
    from number_compiler.resources.ledger import LedgerReservation

    from .mahler_cf_covector import CFProjection
    from .mahler_cf_lucas_carry import LucasCarryReadout, LucasPeriodReadout

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class SettledPow5Inlet:
    """A finite dyadic phase derived from the physical exponent."""

    exponent: int
    cut: int
    unit: int = field(init=False)

    def __post_init__(self) -> None:
        require_integer(self.cut, "settled cut", 4, 18)
        require_integer(self.exponent, "settled exponent", self.cut)
        modulus = 1 << self.cut
        phase = (self.exponent - self.cut) % self.period
        object.__setattr__(self, "unit", pow(5, phase, modulus))

    @property
    def period(self) -> int:
        return 1 << (self.cut - 2)

    def decimal_cut(self, depth: int, advance: int = 0) -> int:
        """Read a lower physical cut of this same source and its advance."""
        require_integer(depth, "inlet depth", 1, self.cut)
        require_integer(advance, "inlet advance", 0)
        modulus = 1 << depth
        phase = (self.cut - depth + advance) % (1 << max(0, depth - 2))
        return int(5**depth) * (self.unit * pow(5, phase, modulus) % modulus)

    def half_return_residue(self) -> int:
        """Issue the first half-sheet inlet after checking its actual partner."""
        partner = self.decimal_cut(self.cut, self.period // 2)
        high = 1 << (self.cut - 1)
        alternate = self.unit ^ high
        scale = int(5**self.cut)
        if partner != scale * alternate:
            raise ArithmeticError("settled inlet did not issue the opposite half sheet")
        return scale * self.unit

    def temporal_covector(
        self,
        width: int,
        rows: int,
        coefficients: tuple[int, ...],
        modulus: int,
        scratch: LedgerReservation,
        *,
        max_observer_terms: int = 4096,
    ) -> CFProjection:
        """Pull an ordered form back through this exact settled inlet."""
        from .mahler_cf_covector import settled_covector

        if self.unit != pow(5, (self.exponent - self.cut) % self.period, 1 << self.cut):
            raise ValueError("settled CF inlet binding changed")
        return settled_covector(
            self.exponent,
            self.cut,
            width,
            rows,
            coefficients,
            modulus,
            ledger=scratch.resource_ledger,
            max_observer_terms=max_observer_terms,
        )

    def lucas_projective_defect(
        self,
        width: int,
        rows: tuple[int, int],
        face: MaskedFace,
        scratch: LedgerReservation,
        *,
        sector: int | None = None,
        max_work: int = 1_000_000,
        exact_counts: bool = False,
        any_sector: bool = False,
        minimum_witness: bool = False,
    ) -> LucasCarryReadout:
        """Use the authenticated settled source law on a selected phase face."""
        from .mahler_cf_lucas_carry import settled_lucas_defect

        if self.unit != pow(5, (self.exponent - self.cut) % self.period, 1 << self.cut):
            raise ValueError("settled Lucas inlet binding changed")
        return settled_lucas_defect(
            self.exponent,
            self.cut,
            width,
            rows,
            face,
            scratch,
            sector=sector,
            max_work=max_work,
            exact_counts=exact_counts,
            any_sector=any_sector,
            minimum_witness=minimum_witness,
        )

    def lucas_projective_period(
        self,
        width: int,
        scratch: LedgerReservation,
        *,
        max_work: int = 1_000_000,
        minimum_witness: bool = True,
    ) -> LucasPeriodReadout:
        """Prove the least F5 projective return of this settled source chart."""
        from .mahler_cf_lucas_carry import settled_lucas_period

        if self.unit != pow(5, (self.exponent - self.cut) % self.period, 1 << self.cut):
            raise ValueError("settled Lucas inlet binding changed")
        return settled_lucas_period(
            self.exponent,
            self.cut,
            width,
            scratch.resource_ledger,
            max_work=max_work,
            minimum_witness=minimum_witness,
        )

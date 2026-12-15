"""Authenticated query interface for one ordered power-of-five block."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
    from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
    from number_compiler.resources.ledger import LedgerReservation

    from .mahler_cf_context_action import Pow5ContextAction
    from .mahler_cf_covector import CFProjection
    from .mahler_cf_lucas_carry import LucasCarryReadout, LucasPeriodReadout
    from .mahler_cf_temporal_weight import Pow5TemporalWeightedAction
    from .mahler_pow5_ordered_blocks import Pow5OrderedBlockSource


@dataclass(frozen=True, slots=True)
class Pow5OrderedBlock:
    """A source-issued chronological product with exact prefix access."""

    _owner: Pow5OrderedBlockSource
    _epoch: int

    @property
    def coefficient_count(self) -> int:
        return self._owner.checked_count(self, self._epoch)

    @property
    def product(self) -> Matrix2:
        return self._owner.checked_product(self, self._epoch)

    def prefix(self, length: int) -> Matrix2:
        """Return the first length coefficients in physical order."""
        return self.segment(0, length)

    def segment(self, start: int, length: int) -> Matrix2:
        """Return a source-authenticated interval in physical order."""
        return self._owner.checked_segment(self, self._epoch, start, length)

    def context_source(self) -> tuple[Pow5OrderedBlockSource, int]:
        """Return the issuer and epoch of this admitted block."""
        self._owner.authenticate_block(self, self._epoch)
        return self._owner, self._epoch

    def context_reservation(self) -> LedgerReservation:
        """Charge an ordered context action to the authenticated source."""
        return self._owner.context_reservation(self, self._epoch)

    def context_action(
        self, slices: tuple[tuple[int, int], ...], context: tuple[int, ...]
    ) -> Pow5ContextAction:
        """Issue a contextual mod-25 action over ordered source intervals."""
        from number_compiler.sequences.antihydra.mahler_cf_context_action import (
            issue_context_action,
        )

        return issue_context_action(self, slices, context)

    def temporal_covector(
        self,
        cut: int,
        width: int,
        rows: int,
        coefficients: tuple[int, ...],
        modulus: int | None,
        *,
        max_observer_terms: int = 4096,
    ) -> CFProjection:
        """Bind a polynomial demand to this block's checked whole-row inlet."""
        from .mahler_cf_covector import settled_covector

        source, epoch = self.context_source()
        start = source.checked_temporal_start(self, epoch)
        with self.context_reservation() as scratch:
            result = settled_covector(
                start,
                cut,
                width,
                rows,
                coefficients,
                modulus,
                ledger=scratch.resource_ledger,
                max_observer_terms=max_observer_terms,
            )
            source.checked_temporal_start(self, epoch)
            return result

    def lucas_projective_defect(
        self,
        cut: int,
        width: int,
        rows: tuple[int, int],
        face: MaskedFace,
        *,
        sector: int | None = None,
        max_work: int = 1_000_000,
        exact_counts: bool = False,
        any_sector: bool = False,
        minimum_witness: bool = False,
    ) -> LucasCarryReadout:
        """Selected projective defect parity or exact support count."""
        from .mahler_cf_lucas_carry import settled_lucas_defect

        source, epoch = self.context_source()
        start = source.checked_temporal_start(self, epoch)
        with self.context_reservation() as scratch:
            result = settled_lucas_defect(
                start,
                cut,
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
            source.checked_temporal_start(self, epoch)
            return result

    def lucas_projective_period(
        self,
        cut: int,
        width: int,
        *,
        max_work: int = 1_000_000,
        minimum_witness: bool = True,
    ) -> LucasPeriodReadout:
        """Prove a settled F5 projective period without opening suffix rows."""
        from .mahler_cf_lucas_carry import settled_lucas_period

        source, epoch = self.context_source()
        start = source.checked_temporal_start(self, epoch)
        with self.context_reservation() as scratch:
            result = settled_lucas_period(
                start,
                cut,
                width,
                scratch.resource_ledger,
                max_work=max_work,
                minimum_witness=minimum_witness,
            )
            source.checked_temporal_start(self, epoch)
            return result

    def temporal_weighted_action(self) -> Pow5TemporalWeightedAction:
        """Issue the bounded temporal prefix action of this single source row."""
        from number_compiler.sequences.antihydra.mahler_cf_temporal_weight import (
            issue_temporal_weighted_action,
        )

        return issue_temporal_weighted_action(self)

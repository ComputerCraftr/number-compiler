"""Radix points from canonical tile applications and certified source morphisms.

Positive powered fields use the shared tile scheduler for general division.
The verified C/C² original-source laws and the finite 1-4-2 cycle retain their
source-only direct observations; they never construct or retain a future field.
Numeric ports support ``2 <= radix <= 2**63`` and scalar results share the
application's capped microblock cache.
"""

from __future__ import annotations

from number_compiler.arithmetic.contracts.exact_tree_context import source_reads_only
from number_compiler.arithmetic.contracts.scoped_handles import (
    ActionProgramID,
    ExactSource,
)
from number_compiler.hashlife.actions.lazy_compiler import UnsupportedInterfaceError
from number_compiler.projection.microblock_cache import (
    ExactMicroblock,
    MicroblockCache,
    MicroblockKey,
)
from number_compiler.projection.radix_fused_action import (
    FusedDivisionAction,
    FusedRadixArena,
    FusedRadixBindingKey,
)
from number_compiler.projection.radix_original_source import OriginalRadixArena
from number_compiler.projection.tile_radix import (
    TileRadixObservation,
)
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.resources.metric_keys import projection as _projection_keys
from number_compiler.resources.metric_keys import shared as _shared_keys
from number_compiler.resources.owned_memo import OwnedMemoAuditSnapshot
from number_compiler.sequences.collatz.admission.cycle import fixed_cycle_target
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm


class RadixProjection:
    """One powered binary provider viewed through exact radix observations."""

    def __init__(
        self,
        radix: int,
        width: int,
        ledger: ResourceLedger,
        microblocks: MicroblockCache | None = None,
        *,
        width_is_upper_bound: bool = False,
    ) -> None:
        if type(radix) is not int or type(width) is not int:
            raise TypeError("radix and binary width must be exact integers")
        if not 2 <= radix <= 1 << 63:
            raise UnsupportedInterfaceError(
                "lazy radix points require 2 <= radix <= 2**63"
            )
        if width < 1:
            raise ValueError("binary width must be positive")
        if type(width_is_upper_bound) is not bool:
            raise TypeError("radix width policy must be boolean")
        self.radix, self.width, self.ledger = radix, width, ledger
        self._width_is_upper_bound = width_is_upper_bound
        self._microblocks = (
            MicroblockCache.shared(ledger) if microblocks is None else microblocks
        )
        if self._microblocks.ledger is not ledger:
            raise ValueError("microblock cache belongs to another index")
        ledger.register_execution_root(self)
        self._fused: FusedRadixArena | None = None
        self._native_source: OriginalRadixArena | None = None
        self._tile_observation: TileRadixObservation | None = None
        self._bound_source: ExactSource | None = None
        self._bound_steps: int | None = None
        fused_owner = ledger.register(
            f"radix-{radix}-fused-bindings-{ledger.owner_count}", "spatial_binding"
        )
        self._fused_actions: OwnedMemo[FusedRadixBindingKey, FusedDivisionAction] = (
            OwnedMemo(ledger, fused_owner, evictable=True)
        )

    @property
    def bound_source(self) -> ExactSource | None:
        """Original source identity bound by a successful digit request."""
        return self._bound_source

    @property
    def bound_steps(self) -> int | None:
        """Physical iteration count bound with the original source."""
        return self._bound_steps

    @property
    def fused_arena(self) -> FusedRadixArena | None:
        """Semantic arena owning the retained original-source fused actions."""
        return self._fused

    @property
    def native_source_arena(self) -> OriginalRadixArena | None:
        """Owner of the original-source encoding, when already initialized."""
        return self._native_source

    def fused_action_audit_snapshot(
        self,
    ) -> OwnedMemoAuditSnapshot[FusedRadixBindingKey, FusedDivisionAction]:
        """Read retained fused associations through the memo's audit interface."""
        return self._fused_actions.audit_snapshot()

    def _source_image_program(self, term: PoweredCollatzTerm) -> ActionProgramID:
        return term.source_image_program()

    def _provider_digit(self, term: PoweredCollatzTerm, index: int) -> int:
        """Observe one digit through a division action in the shared scheduler.

        Completed quotient tiles are canonical scheduler results and can be
        reused by adjacent observations. No continuation/provider backend or
        separate flat quotient word is available here.
        """
        workspace = term.source_image()
        key = MicroblockKey(
            self._source_image_program(term),
            self.radix,
            index + 1,
            0,
            "remainder",
            source_scope=workspace.owner,
        )
        self.ledger.bump(_projection_keys.RADIX_PROVIDER_DIGIT_REQUESTS)
        cached = self._microblocks.get(key)
        if cached is not None:
            self.ledger.bump(_projection_keys.RADIX_PROVIDER_DIGIT_EARLY_HITS)
            return int(cached.encoded)

        # Exterior admission uses the same affine image; a zero remainder
        # alone cannot distinguish an internal zero digit from blank padding.
        digit = term.admitted_radix_digit(self.radix, index)
        term.resource_ledger.bump(_shared_keys.COLLATZ_IMAGE_RADIX_DEMANDS)
        if not 0 <= digit < self.radix:
            raise AssertionError("radix provider produced an invalid digit")
        self._microblocks.put(
            key, ExactMicroblock(digit, max(1, (self.radix - 1).bit_length()))
        )
        self.ledger.bump(_projection_keys.RADIX_PROVIDER_DIGIT_EVALUATIONS)
        return digit

    def _original_affine_digit(
        self, term: PoweredCollatzTerm, index: int, source_skip: int, incoming: int
    ) -> int:
        """Observe the source affine law through canonical prefix summaries."""
        if self._native_source is None:
            self._native_source = OriginalRadixArena(self.ledger)
        encoding = self._native_source.encode(
            term.original_source_construction, self.radix
        )
        return self._native_source.affine_shifted_point(
            encoding, source_skip, index, incoming
        )

    @source_reads_only
    def digit(self, term: PoweredCollatzTerm, index: int) -> int:
        if type(term) is not PoweredCollatzTerm:
            raise TypeError("radix projection requires an owned powered Collatz term")
        if type(index) is not int:
            raise TypeError("digit coordinate must be an exact integer")
        source = term.original_source_construction.validate_source()
        if (
            term.resource_ledger is not self.ledger
            or self._bound_source is not None
            and (source is not self._bound_source or term.steps != self._bound_steps)
        ):
            raise ValueError("radix projection belongs to another binary source")
        observed_width = (
            term.maximum_width if self._width_is_upper_bound else term.width()
        )
        if observed_width != self.width:
            raise ValueError("radix projection belongs to another binary source")
        if not 0 <= index < self.width:
            raise IndexError(index)
        self._bound_source, self._bound_steps = source, term.steps
        # These fixed C/C² kernel identities transport ORIGINAL coordinates:
        # C(2u)=u, C(2u+1)=3(2u+1)+1, C²(4u)=u,
        # C²(4u+2)=3(2u+1)+1, C²(2u+1)=3u+2.
        # There is no temporal itinerary or intermediate field here.
        source_skip, final_shift, affine = 0, 0, False
        native = term.steps <= 2
        if term.steps == 1:
            affine = bool(term.seed_digits[0])
            source_skip = int(not affine)
        elif term.steps == 2:
            if term.seed_digits[0]:
                affine, final_shift = True, 1
            else:
                affine = len(term.seed_digits) > 1 and bool(term.seed_digits[1])
                source_skip = 1 if affine else 2
        # For b=3*2**m, the affine case (3*u+1)>>d has low digit
        # (3*r+1)>>d, r=u mod 2**(m+d), followed by the original suffix.
        # d is at most one and the arithmetic payload is at most 64 bits.
        factor, remainder = divmod(self.radix, 3)
        native = native and (
            not affine or remainder == 0 and factor > 0 and factor & (factor - 1) == 0
        )
        if native:
            low_bits = factor.bit_length() - 1 + final_shift if affine else 0
            source_start = source_skip + low_bits
            if affine and index == 0:
                low = 0
                for position in range(
                    min(low_bits, len(term.seed_digits) - source_skip)
                ):
                    low = self.ledger.observe_arithmetic(
                        low | (term.seed_digits[source_skip + position] << position)
                    )
                    self.ledger.bump(_projection_keys.RADIX_NATIVE_ORIGINAL_BIT_READS)
                self.ledger.bump(
                    "radix_native_odd_constant_queries"
                    if not low_bits
                    else "radix_native_odd_low_limb_queries"
                )
                return (
                    self.ledger.observe_arithmetic(
                        self.ledger.observe_arithmetic(3 * low) + 1
                    )
                    >> final_shift
                )
            if source_start >= len(term.seed_digits):
                raise IndexError(index)
            if self._native_source is None:
                self._native_source = OriginalRadixArena(self.ledger)
            source_index = index - int(affine)
            # The two-step compatibility path retains its certified complete
            # original encoding for source-audit callers.  Its scalar query can
            # still use the bounded observation and avoid rescanning that full
            # encoding once per requested digit.
            encoding = (
                self._native_source.encode(
                    term.original_source_construction, self.radix
                )
                if term.steps == 2
                else None
            )
            bounded = self._native_source.bounded_shifted_point(
                term.original_source_construction,
                self.radix,
                source_start,
                source_index,
            )
            if bounded is not None:
                self.ledger.bump(_projection_keys.RADIX_NATIVE_BOUNDED_SOURCE_QUERIES)
                return bounded
            if encoding is None:
                encoding = self._native_source.encode(
                    term.original_source_construction, self.radix
                )
            self.ledger.bump(
                "radix_native_odd_shift_queries"
                if affine
                else "radix_native_source_queries"
            )
            return self._native_source.shifted_point(
                encoding, source_start, source_index
            )
        # Reuse the certified physical three-cycle after the C/C² original
        # source morphisms.  The native routes intentionally retain their
        # immutable source encoding for the public source-audit contract.
        cycle_value = fixed_cycle_target(term.seed_digits, term.steps)
        if cycle_value is not None:
            self.ledger.bump(_projection_keys.RADIX_FIXED_CYCLE_OBSERVATIONS)
            if index == 0:
                return cycle_value % self.radix
            if index == 1 and cycle_value >= self.radix:
                return cycle_value // self.radix
            if index == 2 and self.radix == 2 and cycle_value == 4:
                return 1
            raise IndexError(index)
        if affine and (
            term.steps == 2 or term.steps == 1 and (index >= 4 or self.radix > 12)
        ):
            # (3*(2u+1)+1)/2=3u+2; no intermediate odd endpoint.
            return self._original_affine_digit(
                term, index, source_skip + final_shift, 2 if final_shift else 1
            )
        # The small source/C1 fused interface is a bounded kernel shortcut.
        # Other providers use binary division powers in the shared scheduler.
        if term.steps <= 1 and self.radix <= 12 and index < 4:
            key = FusedRadixBindingKey(index)
            action = self._fused_actions.get(key)
            if action is None:
                # Reserve the association before constructing its semantic DAG;
                # successful publication cannot leave an orphaned action.
                self.ledger.reserve(self._fused_actions.owner, entries=1)
                try:
                    if self._fused is None:
                        self._fused = FusedRadixArena(self.ledger)
                    physical = term.steps == 1 and term.seed % 2 == 1
                    shift = int(term.steps == 1 and not physical)
                    action = self._fused.compile(
                        term.seed_digits,
                        radix=self.radix,
                        stages=index + 1,
                        physical=physical,
                        shift=shift,
                    )
                    self._fused_actions.publish_reserved(key, action)
                except BaseException:
                    self.ledger.release(self._fused_actions.owner, entries=1)
                    raise
            else:
                self.ledger.bump(_projection_keys.RADIX_FUSED_BINDING_HITS)
            if self._fused is None:
                raise AssertionError("fused binding has no semantic arena")
            return self._fused.digit(action)
        return self._provider_digit(term, index)


@source_reads_only
def collatz_radix_digit(term: PoweredCollatzTerm, radix: int, index: int) -> int:
    if type(term) is not PoweredCollatzTerm:
        raise TypeError("radix projection requires an owned powered Collatz term")
    if type(radix) is not int or type(index) is not int:
        raise TypeError("radix and digit coordinate must be exact integers")
    if radix < 2:
        raise ValueError("radix must be at least two")
    if radix > 1 << 63:
        raise UnsupportedInterfaceError(
            "lazy radix points require 2 <= radix <= 2**63; use explicit digits/materialize for wider radices"
        )
    if index < 0:
        raise IndexError(index)
    # Scalar observations use the proved upper bound for admission.  The
    # binary point or radix carry result decides exact exterior coordinates;
    # computing the complete active width first would turn one digit request
    # into an unrelated width query.
    width = term.maximum_width
    if not 0 <= index < width:
        raise IndexError(index)
    term.resource_ledger.bump(_projection_keys.RADIX_OBSERVATIONS)
    if radix & (radix - 1) == 0:
        symbol = term.point_radix_symbol(radix, index)
        if symbol == radix:
            raise IndexError(index)
        return term.resource_ledger.observe_arithmetic(symbol)
    projection = term.radix_application(radix, width)
    return projection.digit(term, index)


__all__ = ["RadixProjection", "collatz_radix_digit"]

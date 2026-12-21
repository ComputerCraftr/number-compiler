"""Canonical nth-term projection/materialization API for all supported families."""

from __future__ import annotations

from collections import OrderedDict
from collections.abc import Callable, Hashable, Iterator
from dataclasses import dataclass, replace
from math import ceil, log2
from typing import TYPE_CHECKING, TypeVar
from weakref import ref

from number_compiler.api.comma_term import CommaTermPayload
from number_compiler.api.elementary_payloads import (
    FermatTermPayload,
    MersenneTermPayload,
    ScalarTermPayload,
)
from number_compiler.api.query_types import FirstPalindromeQuery, TermQuery
from number_compiler.api.reverse_payloads import (
    DoubleReverseTermPayload,
    FiveReverseTermPayload,
    PoweredReverseAddTermPayload,
    XorRev8TermPayload,
)
from number_compiler.api.symbolic_terms import SymbolicExpression, initialize_projected
from number_compiler.arithmetic.contracts.exact_tree_context import source_reads_only
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import digits_lsd, value_from_lsd_digits
from number_compiler.arithmetic.fields.symbolic_extent import (
    Extent,
)
from number_compiler.resources.metric_keys import api as _api_metrics
from number_compiler.resources.metric_keys import shared as _shared_metrics
from number_compiler.resources.output_stream_metrics import measured_output_stream

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.api.query_types import (
        AntihydraTermQuery,
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        ReverseAddTermQuery,
    )
    from number_compiler.api.reversal_phase import ReversalHermiteCoefficient
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        SelectedWidth,
    )
    from number_compiler.arithmetic.formula.formula import FormulaRoot
    from number_compiler.arithmetic.functions.state_reduction import (
        ReverseAddGrowthState,
    )
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.temporal_diagnostic_records import (
        TemporalExecutionDiagnostics,
    )
    from number_compiler.sequences.antihydra.gain_hasse import GainCoefficient
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm, Run
    from number_compiler.sequences.collatz.execution.block_power import (
        PoweredCollatzTerm,
    )
    from number_compiler.sequences.collatz.execution.character import (
        CollatzGrowthCharacter,
        CollatzRadialCharacter,
    )
    from number_compiler.sequences.collatz.execution.power_metrics import (
        CollatzPhysicalBlockMetrics,
    )


_PoweredOwner = TypeVar("_PoweredOwner")


@dataclass(frozen=True, slots=True)
class ProjectionMetrics:
    """Descriptor shape shared by every projected family."""

    family: FamilyId
    index: int
    descriptor_nodes: int
    descriptor_bits: int
    width: Extent | None


@dataclass(frozen=True, slots=True)
class PoweredProjectionMetrics(ProjectionMetrics):
    """Measured family descriptor construction work."""

    construction_steps: int


@dataclass(frozen=True, slots=True)
class PrimeProjectionMetrics(PoweredProjectionMetrics):
    """Prime-selection measurements retained before disposal."""

    projection_work: int
    prime_block_compilations: int | None = None
    prime_max_block_length: int | None = None
    prime_dag_states: int | None = None
    prime_cache_hits: int | None = None
    prime_factor_stages: int | None = None
    prime_discovery_queries: int | None = None
    prime_peak_pending_frames: int | None = None
    prime_retained_entries: int | None = None
    prime_arithmetic_bit_work: int | None = None
    prime_parent_gap_positions_materialized: int | None = None
    shared_cache_hits: int | None = None
    shared_cache_misses: int | None = None
    shared_cache_entries: int | None = None
    shared_cache_bytes: int | None = None
    shared_cache_evictions: int | None = None
    shared_cache_bypasses: int | None = None
    shared_cache_publications: int | None = None
    prime_admission_work: int | None = None
    prime_scheduler_work: int | None = None
    prime_scheduler_peak_entries: int | None = None
    prime_scheduler_counters: tuple[tuple[str, int], ...] | None = None
    prime_birth_innovation_collapses: int | None = None
    prime_birth_innovation_stages: int | None = None
    prime_native_work: int | None = None
    prime_native_peak_rows: int | None = None


@dataclass(frozen=True, slots=True)
class FormulaTermPayload:
    root: FormulaRoot
    radix: int

    def __post_init__(self) -> None:
        from number_compiler.arithmetic.formula.formula import FormulaRoot

        if type(self.root) is not FormulaRoot:
            raise TypeError("formula payload requires a canonical formula root")
        require_integer(self.radix, "formula radix", 2)

    @property
    def estimated_bit_length(self) -> int:
        if self.radix == 2:
            return self.root.width
        return max(1, ceil(self.root.width * log2(self.radix)))

    def digits(self) -> tuple[int, ...]:
        from number_compiler.hashlife.execution.evaluator import materialize_values

        return tuple(map(int, materialize_values(self.root)))

    def iter_digits(self, *, reverse: bool = False) -> Iterator[int]:
        from number_compiler.hashlife.execution.evaluator import iter_values

        if type(reverse) is not bool:
            raise TypeError("reverse must be a Boolean")
        return (int(value) for value in iter_values(self.root, reverse=reverse))

    @source_reads_only
    def digit(self, index: int) -> int:
        from number_compiler.hashlife.execution.evaluator import value_at

        index = require_integer(index, "digit coordinate")
        if not 0 <= index < self.root.width:
            raise IndexError(index)
        return int(value_at(self.root, index))

    def materialize(self, *, max_bits: int) -> int:
        max_bits = require_integer(max_bits, "output bit cap", 0)
        if self.estimated_bit_length > max_bits:
            raise ValueError((self.estimated_bit_length, max_bits))
        return value_from_lsd_digits(self.iter_digits(), self.radix)


@dataclass(frozen=True, slots=True)
class PoweredCollatzTermPayload:
    term: PoweredCollatzTerm
    radix: int

    def __post_init__(self) -> None:
        from number_compiler.sequences.collatz.execution.block_power import (
            PoweredCollatzTerm,
        )

        if type(self.term) is not PoweredCollatzTerm:
            raise TypeError("powered Collatz payload requires its exact term type")
        require_integer(self.radix, "Collatz payload radix", 2)

    @property
    def estimated_bit_length(self) -> int:
        # Construction must remain independent of endpoint execution.  The
        # physical Collatz map can grow by at most two binary digits per tick,
        # so this is a conservative symbolic cap rather than an eager width
        # projection.
        return self.term.maximum_width

    def materialize(self, *, max_bits: int) -> int:
        return self.term.materialize(max_bits=max_bits)

    def digits(self) -> tuple[int, ...]:
        if self.radix == 2:
            return self.term.digits()
        return tuple(self._forward_digits())

    def iter_digits(self, *, reverse: bool = False) -> Iterator[int]:
        if type(reverse) is not bool:
            raise TypeError("reverse must be a Boolean")
        if reverse:
            return iter(reversed(tuple(self._forward_digits())))
        return self._forward_digits()

    def _forward_digits(self) -> Iterator[int]:
        if self.radix == 2:
            return self.term.iter_digits()

        def projected() -> Iterator[int]:
            # Explicit full-output lowering happens once, on first demand.
            # It must not become one source-image reconstruction per digit.
            ledger = self.term.resource_ledger
            ledger.bump(_api_metrics.COLLATZ_RADIX_CONVERSION_REQUESTS)
            try:
                value = self.materialize(max_bits=self.term.maximum_width)
                ledger.bump(
                    _api_metrics.COLLATZ_RADIX_CONVERSION_OPERAND_BITS,
                    value.bit_length(),
                )
                digits = digits_lsd(value, self.radix)
            except BaseException:
                ledger.bump(_api_metrics.COLLATZ_RADIX_CONVERSION_FAILURES)
                raise
            for digit in digits:
                ledger.bump(_api_metrics.COLLATZ_RADIX_CONVERSION_EMITTED_DIGITS)
                yield int(digit)

        return measured_output_stream(
            self.term.resource_ledger, "collatz_output_stream", projected
        )

    @source_reads_only
    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if index < 0:
            raise IndexError(index)
        if self.radix == 2:
            return self.term.digit(index)
        from number_compiler.projection.lazy_radix import collatz_radix_digit

        return collatz_radix_digit(self.term, self.radix, index)

    def power_metrics(self) -> CollatzPhysicalBlockMetrics:
        return self.term.metrics()


@dataclass(frozen=True, slots=True)
class AntihydraTermPayload:
    """Lazy total arithmetic image of the pinned blank-tape source."""

    term: AntihydraArithmeticTerm

    def __post_init__(self) -> None:
        from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm

        if type(self.term) is not AntihydraArithmeticTerm:
            raise TypeError("Antihydra payload requires its exact arithmetic owner")

    @property
    def estimated_bit_length(self) -> int:
        # Each source return maps h to h+floor(h/2), increasing bit width by
        # at most one. This bound rejects impossible output budgets without
        # forcing the lazy arithmetic image.
        return 4 + self.term.requested

    def materialize(self, *, max_bits: int) -> int:
        max_bits = require_integer(max_bits, "output bit cap", 0)
        value = self.term.value()
        if value.bit_length() > max_bits:
            raise ValueError((value.bit_length(), max_bits))
        return value

    def digits(self) -> tuple[int, ...]:
        ledger = self.term.ledger
        ledger.bump(_api_metrics.ANTIHYDRA_OUTPUT_STREAM_REQUESTS)
        ledger.bump(_shared_metrics.ANTIHYDRA_DIGIT_CONVERSION_REQUESTS)
        try:
            value = self.term.value()
            ledger.bump(
                _shared_metrics.ANTIHYDRA_DIGIT_CONVERSION_OPERAND_BITS,
                value.bit_length(),
            )
            digits = digits_lsd(value, 2)
        except BaseException:
            ledger.bump(_api_metrics.ANTIHYDRA_OUTPUT_STREAM_FAILURES)
            ledger.bump(_shared_metrics.ANTIHYDRA_DIGIT_CONVERSION_FAILURES)
            raise
        ledger.bump(_api_metrics.ANTIHYDRA_OUTPUT_STREAM_EMITTED_DIGITS, len(digits))
        ledger.bump(
            _shared_metrics.ANTIHYDRA_DIGIT_CONVERSION_EMITTED_DIGITS, len(digits)
        )
        return digits

    @source_reads_only
    def digit(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        return self.term.digit(index)

    def info(self) -> dict[str, object]:
        result = self.term.result()
        return {
            "requested_returns": result.requested,
            "completed_arithmetic_returns": result.returns,
            "h": result.h,
            "ledger": result.balance,
            "minimum_ledger": result.minimum,
            "first_failure_index": result.first_failure_index,
            "source_binding": result.source_binding,
            "total_arithmetic": True,
            "physical_roof_evaluated": self.term.physical_run_published,
        }

    def physical_run(self) -> Run:
        return self.term.physical_run()

    def power_metrics(self) -> dict[str, object]:
        return self.term.metrics()


TermPayload = (
    PoweredReverseAddTermPayload
    | DoubleReverseTermPayload
    | FiveReverseTermPayload
    | XorRev8TermPayload
    | PoweredCollatzTermPayload
    | AntihydraTermPayload
    | CommaTermPayload
    | FormulaTermPayload
    | FermatTermPayload
    | MersenneTermPayload
    | ScalarTermPayload
)


@dataclass(frozen=True, slots=True, init=False)
class ProjectedNumberTerm:
    family: FamilyId
    index: int
    parameter: int | None
    source_radix: int | None
    _symbolic: SymbolicExpression
    payload: TermPayload
    metrics: ProjectionMetrics

    def __init__(
        self,
        family: FamilyId,
        index: int,
        parameter: int | None,
        source_radix: int | None,
        symbolic: str | SymbolicExpression,
        payload: TermPayload,
        metrics: ProjectionMetrics,
    ) -> None:
        initialize_projected(
            self, family, index, parameter, source_radix, symbolic, payload, metrics
        )

    def resource_ledger(self) -> ResourceLedger | None:
        """Return the already-issued owner ledger without starting execution."""
        owner = self.payload
        if isinstance(
            owner,
            (
                PoweredReverseAddTermPayload,
                PoweredCollatzTermPayload,
                DoubleReverseTermPayload,
                FiveReverseTermPayload,
                XorRev8TermPayload,
            ),
        ):
            return owner.term.resource_ledger
        if isinstance(owner, (AntihydraTermPayload, CommaTermPayload)):
            return owner.term.ledger
        return None

    def execution_metrics(self) -> TemporalExecutionDiagnostics | None:
        """Snapshot existing execution work without evaluating the source."""
        ledger = self.resource_ledger()
        if ledger is None:
            return None
        from number_compiler.resources.temporal_diagnostics import (
            collect_temporal_diagnostics_snapshot,
        )

        return collect_temporal_diagnostics_snapshot(ledger)

    @property
    def symbolic(self) -> str:
        return self.symbolic_expression.render()

    @property
    def symbolic_expression(self) -> SymbolicExpression:
        return self._symbolic

    @property
    def estimated_bit_length(self) -> Extent:
        return self.payload.estimated_bit_length

    def materialize(self, *, max_bits: int = 1_000_000) -> int:
        return self.payload.materialize(
            max_bits=require_integer(max_bits, "output bit cap", 0)
        )

    def source_digits(self) -> tuple[int, ...] | None:
        if isinstance(
            self.payload,
            (
                FormulaTermPayload,
                PoweredReverseAddTermPayload,
                DoubleReverseTermPayload,
                FiveReverseTermPayload,
                XorRev8TermPayload,
                PoweredCollatzTermPayload,
                AntihydraTermPayload,
                CommaTermPayload,
            ),
        ):
            return self.payload.digits()
        return None

    def digit(self, index: int) -> int:
        """Evaluate one source-radix digit without materializing the word."""
        if isinstance(
            self.payload,
            (DoubleReverseTermPayload, FiveReverseTermPayload, XorRev8TermPayload),
        ):
            return self.payload.digit(index)
        if isinstance(self.payload, PoweredReverseAddTermPayload):
            index = require_integer(index, "digit coordinate")
            if index < 0:
                raise IndexError(index)
            self.payload.term.prepare_recursive_source_authority()
        return self._digit_source_only(index)

    def read_digit_band(self, start: int, count: int) -> tuple[int, ...]:
        """Read a units-first digit band in the selected source radix."""
        if isinstance(
            self.payload,
            (
                CommaTermPayload,
                DoubleReverseTermPayload,
                FiveReverseTermPayload,
                XorRev8TermPayload,
            ),
        ):
            return self.payload.term.read_digit_band(start, count)
        raise TypeError(f"{self.family} term has no digit-band projection")

    @source_reads_only
    def _digit_source_only(self, index: int) -> int:
        index = require_integer(index, "digit coordinate")
        if isinstance(self.payload, PoweredReverseAddTermPayload):
            return self.payload.digit(index)
        if isinstance(
            self.payload,
            (
                PoweredCollatzTermPayload,
                AntihydraTermPayload,
                CommaTermPayload,
                FormulaTermPayload,
                FermatTermPayload,
                MersenneTermPayload,
            ),
        ):
            return self.payload.digit(index)
        raise TypeError(f"{self.family} term has no source-radix digit projection")


# Soft per-owner limits in ledger units for cached 2rev10 execution. These are
# retention limits, not allocation limits on a caller's live computation.
# A 400-digit, 256-step warm control peaks at about 46k entries. Keep room
# for that working set while preventing oversized owners from staying cached.
_DOUBLE_REVERSE_RETENTION = (100_000, 50_000)


@dataclass(slots=True, weakref_slot=True)
class _RetentionSlot:
    """A single revocable cache reference, independent of the compiler LRU."""

    owner: object | None


class NumberCompiler:
    """Project and materialize exact nth terms without family-specific frontends.

    A367620 uses one-based OEIS indices. Other iteration indices are zero-based.
    ``prime`` means the zero-based prime at or above
    ``start``.  ``mersenne`` uses the conventional exponent parameter, so term
    index ``p`` is ``2**p-1`` and requires ``p>=1``.

    A bounded cache keeps the complete execution owner for recently requested
    powered terms. Repeated observations share that owner's cumulative metrics
    and HashLife results. Different sources and powers retain separate ledgers;
    Collatz radix views share their existing binary term owner. Set
    ``max_cached_terms=0`` for independent cold requests.
    Like the underlying mutable execution owners, this compiler is intended
    for serial use. The compiler also releases its own reference to 2rev10
    owners that grow past the cache's ledger watermark; their callers can
    still use them under the original request limits. At the default eight
    owner slots, cached 2rev10 owners together hold at most 800,000 node
    units and 400,000 entries. A transient crossing can also retire the
    cache reference, even if the eventual result would fit.
    """

    def __init__(
        self,
        *,
        max_cached_terms: int = 8,
        max_context_nodes: int | None = None,
        max_cache_entries: int | None = None,
        shared_cache: bool = True,
    ) -> None:
        if type(shared_cache) is not bool:
            raise TypeError("shared_cache must be a bool")
        self._shared_cache = shared_cache
        self._max_cached_terms = require_integer(
            max_cached_terms, "powered term cache capacity", 0
        )
        self._max_context_nodes = (
            None
            if max_context_nodes is None
            else require_integer(max_context_nodes, "context node budget", 0)
        )
        self._max_cache_entries = (
            None
            if max_cache_entries is None
            else require_integer(max_cache_entries, "cache entry budget", 0)
        )
        self._powered_terms: OrderedDict[Hashable, _RetentionSlot] = OrderedDict()
        self._powered_hits = self._powered_misses = self._powered_evictions = 0

    @property
    def shared_cache(self) -> bool:
        """Process-cache policy supplied to family projection adapters."""
        return self._shared_cache

    @property
    def max_context_nodes(self) -> int | None:
        """Context budget supplied to family projection adapters."""
        return self._max_context_nodes

    @property
    def max_cache_entries(self) -> int | None:
        """Memo budget supplied to family projection adapters."""
        return self._max_cache_entries

    def _discard_retired_slots(self) -> None:
        retired = [
            key for key, slot in self._powered_terms.items() if slot.owner is None
        ]
        for key in retired:
            del self._powered_terms[key]
        self._powered_evictions += len(retired)

    def powered_cache_info(self) -> dict[str, int]:
        """Report API-owner reuse separately from each term's runtime ledger."""
        self._discard_retired_slots()
        return {
            "capacity": self._max_cached_terms,
            "retained_terms": len(self._powered_terms),
            "hits": self._powered_hits,
            "misses": self._powered_misses,
            "evictions": self._powered_evictions,
        }

    def clear_powered_cache(self) -> None:
        """Release API references; already returned terms remain usable."""
        self._powered_terms.clear()

    @staticmethod
    def clear_shared_cache() -> None:
        """Clear process summaries and invalidate outstanding cache leases."""
        from number_compiler.resources.process_cache import clear_process_cache

        clear_process_cache()

    def powered_term(
        self,
        key: Hashable,
        expected_type: type[_PoweredOwner],
        create: Callable[[], _PoweredOwner],
        is_valid: Callable[[_PoweredOwner], bool],
        *,
        retain: Callable[[_PoweredOwner], bool] | None = None,
        double_reverse_retention: Callable[[_PoweredOwner], tuple[ResourceLedger, int]]
        | None = None,
    ) -> _PoweredOwner:
        """Reuse one family-admitted owner without knowing family semantics.

        Projection adapters own keys, construction, and source/budget checks.
        This shared boundary only enforces exact owner type, validity, and LRU
        retention; it never reconstructs or interprets a family action.
        A retention predicate may reject an incomplete or unretained result
        without evicting an existing owner.
        """
        self._discard_retired_slots()
        cached = self._powered_terms.get(key)
        if cached is not None:
            found = cached.owner
            if type(found) is expected_type and is_valid(found):
                self._powered_terms.move_to_end(key)
                self._powered_hits += 1
                return found
            del self._powered_terms[key]
            self._powered_evictions += 1

        self._powered_misses += 1
        term = create()
        if type(term) is not expected_type:
            raise TypeError("powered owner factory returned a foreign owner")
        if not self._max_cached_terms or (retain is not None and not retain(term)):
            return term
        slot = _RetentionSlot(term)
        if double_reverse_retention is not None:
            ledger, fixed_nodes = double_reverse_retention(term)
            total_nodes, entries = _DOUBLE_REVERSE_RETENTION
            nodes = total_nodes - fixed_nodes
            if ledger.nodes > nodes or ledger.entries > entries:
                return term
            # The execution ledger may reach its own slot, never the compiler
            # dictionary or a foreign owner. Eviction destroys the slot, so an
            # old callback cannot evict a later owner with the same key.
            slot_ref = ref(slot)

            def retire() -> None:
                if (current := slot_ref()) is not None:
                    current.owner = None

            ledger.retention_watch = (nodes, entries, retire)
            ledger.note_store_mutation()
        if len(self._powered_terms) == self._max_cached_terms:
            self._powered_terms.popitem(last=False)
            self._powered_evictions += 1
        self._powered_terms[key] = slot
        return term

    def project(self, query: TermQuery) -> ProjectedNumberTerm:
        """Project one already-validated, family-specific execution query."""
        from number_compiler.api.registry_adapters import resolve_projection_adapter

        adapter = resolve_projection_adapter(query)
        return adapter(self, query)

    def first_palindrome(self, query: FirstPalindromeQuery) -> int | None:
        """Return the earliest positive generation, or absence through the horizon."""
        if type(query) is not FirstPalindromeQuery:
            raise TypeError("first_palindrome requires a FirstPalindromeQuery")
        if query.horizon == 0:
            return None
        source = self.project(query.source).payload
        if isinstance(source, PoweredReverseAddTermPayload):
            return source.term.first_palindrome_within(
                query.horizon, shared_cache=self.shared_cache
            )
        if not isinstance(source, DoubleReverseTermPayload):
            raise TypeError("palindrome search requires a reversal producer")
        if not self._max_cached_terms:
            with source.term as term:
                return term.first_palindrome_within(query.horizon)
        return source.term.first_palindrome_within(query.horizon)

    def project_digit(self, query: TermQuery, coordinate: int) -> int:
        """Demand one digit from a typed query without a parameter bag."""
        digit_index = require_integer(coordinate, "digit coordinate")
        if digit_index < 0:
            raise IndexError(digit_index)
        return self.project(query).digit(digit_index)

    def project_reversal_phase(
        self,
        query: DoubleReverseTermQuery | FiveReverseTermQuery | ReverseAddTermQuery,
        demand: LucasPhaseDemand,
        channel: str = "width",
    ) -> SelectedWidth | ReversalHermiteCoefficient:
        """Read one selected phase response directly from its reversal source."""
        from number_compiler.api.reversal_phase import project_selected_phase

        return project_selected_phase(query, demand, channel)

    def project_antihydra_gain_coefficient(
        self,
        query: AntihydraTermQuery,
        order: int,
        precision: int,
        *,
        shifted: bool = False,
        max_work: int = 1_000_000,
    ) -> GainCoefficient:
        """Read one scaled-numerator coefficient using the bounded source owner."""
        from number_compiler.api.query_types import AntihydraTermQuery
        from number_compiler.arithmetic.fields.gain_coefficient import (
            gain_prefix_extent,
        )

        if type(query) is not AntihydraTermQuery:
            raise TypeError("gain coefficient requires an AntihydraTermQuery")
        extent = gain_prefix_extent(query.index, order, precision)
        prefix = self.project(replace(query, index=extent)).payload
        if not isinstance(prefix, AntihydraTermPayload):
            raise TypeError("gain coefficient received a foreign source")
        return prefix.term.gain_coefficient(
            query.index, order, precision, shifted=shifted, max_work=max_work
        )

    def project_reverse_add_growth_state(
        self,
        seed: int,
        *,
        base: int = 10,
    ) -> ReverseAddGrowthState:
        """Project the reverse-add radial boundary order and sign only.

        This is the 196-style lazy forcing coordinate: ``boundary_offset`` is
        the z-adic radial order of the first non-neutral pair coefficient and
        ``relation`` is its -1/0/+1 unit phase.  No carry field, successor
        formula, or output digit word is constructed.
        """
        from number_compiler.arithmetic.functions.state_reduction import (
            ReverseAddGrowthState,
        )

        value = require_integer(seed, "seed", 0)
        base = require_integer(base, "base", 2)
        digits = digits_lsd(value, base)
        pair = tuple(digits[i] + digits[-1 - i] for i in range(len(digits)))
        return ReverseAddGrowthState.from_pair(pair, base=base)

    def project_reverse_add_boundary_phase(self, seed: int, *, base: int = 10) -> int:
        """Project only the reverse-add boundary sign, without carry state."""
        return self.project_reverse_add_growth_state(seed, base=base).relation

    def project_reverse_add_growth(self, seed: int, *, base: int = 10) -> int:
        """Return the next reverse-add length-growth bit from boundary phase only."""
        return self.project_reverse_add_growth_state(seed, base=base).growth

    def project_collatz_growth(self, seed: int) -> CollatzGrowthCharacter:
        """Project only the next accelerated growth bit from ``chi_4(seed)``.

        This deliberately bypasses orbit construction and exact valuation/root
        germ acquisition.
        """
        from number_compiler.sequences.collatz.execution.character import (
            collatz_growth_character_value,
        )

        return collatz_growth_character_value(require_integer(seed, "seed", 1))

    def project_collatz_radial_character(
        self,
        seed: int,
        order: int,
    ) -> CollatzRadialCharacter:
        """Project the cyclic radial phase needed by an order-``m`` observer.

        No Collatz successor, parity word, or root-germ state is constructed.
        For compressed radix-four sources use ``collatz_radial_character_word``
        directly so the full valuation coordinate need not be retained.
        """
        from number_compiler.sequences.collatz.execution.character import (
            collatz_radial_character_value,
        )

        return collatz_radial_character_value(
            require_integer(seed, "seed", 1), require_integer(order, "order", 0)
        )

    def nth_rational_double_reverse(
        self,
        seed: Fraction,
        ticks: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Read an even physical tick in the original radix-marked frame.

        A terminating seed retains its initial decimal scale. A repeating
        seed uses an open infinite tail: right carry, then ordinary doubling.
        """
        from number_compiler.api.query_types import DoubleReverseTermQuery
        from number_compiler.sequences.double_reverse.rational import (
            checked_finite_marker,
            checked_finite_readout,
            finite_radix_scale,
            iterate_repeating,
            require_even_inputs,
            validate_finite_scale,
        )

        require_even_inputs(seed, ticks, max_steps, max_state_bits)
        scale = finite_radix_scale(seed, max_state_bits)
        if scale is None:
            return iterate_repeating(seed, ticks, max_state_bits)
        if not ticks:
            validate_finite_scale(seed, scale, max_state_bits)
            return seed
        source_integer = checked_finite_marker(seed, scale, max_state_bits)
        value = self.nth(
            DoubleReverseTermQuery(
                ticks,
                seed=source_integer,
                max_steps=max_steps,
                max_state_bits=max_state_bits,
            ),
            max_bits=max_state_bits,
        )
        return checked_finite_readout(value, scale)

    def sqrt_double_reverse_band(
        self,
        radicand: Fraction,
        ticks: int,
        start: int,
        count: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        max_work: int = 1_000_000,
    ) -> tuple[int, ...]:
        """Read an exact even-tick window for an irrational square-root seed."""
        return self.root_double_reverse_band(
            radicand,
            2,
            ticks,
            start,
            count,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            max_work=max_work,
        )

    def nth_root_double_reverse(
        self,
        radicand: Fraction,
        degree: int,
        ticks: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Evaluate a rational perfect-root source at an even tick."""
        from number_compiler.sequences.double_reverse.radix_window import exact_root
        from number_compiler.sequences.double_reverse.rational import (
            require_even_inputs,
        )

        require_even_inputs(radicand, ticks, max_steps, max_state_bits)
        root = exact_root(radicand, degree, max_state_bits)
        if root is None:
            raise ValueError("irrational root requires a digit band")
        return self.nth_rational_double_reverse(
            root, ticks, max_steps=max_steps, max_state_bits=max_state_bits
        )

    def root_double_reverse_band(
        self,
        radicand: Fraction,
        degree: int,
        ticks: int,
        start: int,
        count: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        max_work: int = 1_000_000,
    ) -> tuple[int, ...]:
        """Read a window for an irrational exact nth-root source."""
        from number_compiler.sequences.double_reverse.radix_window import root_even_band

        return root_even_band(
            radicand,
            ticks,
            start,
            count,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            max_work=max_work,
            degree=degree,
        )

    def nth(self, query: TermQuery, *, max_bits: int = 1_000_000) -> int:
        max_bits = require_integer(max_bits, "output bit cap", 0)
        projected = self.project(query)
        if (
            isinstance(projected.payload, AntihydraTermPayload)
            and projected.payload.estimated_bit_length > max_bits
        ):
            raise ValueError((projected.payload.estimated_bit_length, max_bits))
        return projected.materialize(max_bits=max_bits)


__all__ = [
    "AntihydraTermPayload",
    "CommaTermPayload",
    "DoubleReverseTermPayload",
    "FiveReverseTermPayload",
    "FermatTermPayload",
    "FormulaTermPayload",
    "MersenneTermPayload",
    "NumberCompiler",
    "PoweredCollatzTermPayload",
    "PoweredProjectionMetrics",
    "PrimeProjectionMetrics",
    "PoweredReverseAddTermPayload",
    "ProjectedNumberTerm",
    "ProjectionMetrics",
    "ScalarTermPayload",
    "TermPayload",
]

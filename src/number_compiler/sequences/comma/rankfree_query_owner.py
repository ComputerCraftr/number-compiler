"""Public source-20 query owner backed by the admitted indexed cycle."""

from __future__ import annotations

from collections.abc import Generator
from os import environ
from threading import RLock
from typing import cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.metric_keys import comma as comma_keys
from number_compiler.resources.output_stream_metrics import (
    initialize_output_stream_metrics,
    measured_output_stream,
)
from number_compiler.resources.process_cache import get_process_cache
from number_compiler.sequences.comma.arithmetic import (
    cycle_transfer,
    decimal_sector,
    sector_tropical,
)
from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
)
from number_compiler.sequences.comma.decimal_collar import DecimalCollar
from number_compiler.sequences.comma.entry_decimal import EntryOffsetCut
from number_compiler.sequences.comma.native_tile_receiver import (
    NativeTileScratchRefusal,
    native_decimal_band,
    native_decimal_kernel,
    native_decimal_word,
    unpack_decimal_word,
)
from number_compiler.sequences.comma.packed_entry_band import (
    PackedEntryBand,
    RationalBandAction,
    issued_entry_band,
    rational_action_digits,
    read_entry_band,
    read_rational_action,
)
from number_compiler.sequences.comma.rational_entry_readout import (
    RationalEntryCut,
    read_wide_rational_band,
)
from number_compiler.sequences.comma.source_cycle_store import (
    SourceCycleLease,
    SourceCycleStore,
    registered_source_cycle_release,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SourceStopObservation,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    PhysicalFragment,
    SignedSourceCut,
)

__all__ = ["RankFreeCommaTerm"]

_COLLAR_BITS = 256
_MIN_SPATIAL_INDEX_BITS = 192
_AFFINE_TILE_CAPACITY = 32
# Cheap prefilter for the first 924-decade phase wrap. The locator still
# checks the exact lower and upper cut boundaries before issuing anything.
_RATIONAL_ENTRY_INDEX_BITS = (3081, 3082)
DecimalView = DecimalCollar | EntryOffsetCut | RationalEntryCut | CycleEntryCut


def _decimal_coordinates(
    receipt: DecimalSourceCut | DecimalCollar | CycleEntryCut,
) -> tuple[object, ...]:
    if isinstance(receipt, DecimalCollar):
        return (
            receipt.low,
            receipt.run_digit,
            receipt.run_length,
            receipt.high,
            receipt.width,
        )
    if isinstance(receipt, SignedSourceCut):
        return receipt.coefficient, receipt.exponent, receipt.correction
    if isinstance(receipt, CycleEntryCut):
        return receipt.source_coordinates()
    if isinstance(receipt, RationalEntryCut):
        return (
            receipt.index,
            receipt.coefficient,
            receipt.exponent,
            receipt.multiplier,
            receipt.beta,
            receipt.numerator,
            receipt.offset,
            receipt.denominator,
        )
    return (
        receipt.coefficient,
        receipt.exponent,
        receipt.multiplier,
        receipt.cut,
        receipt.beta,
    )


class RankFreeCommaTerm:
    """One one-based source-20 query, with a revocable ledger-owned lease."""

    def __init__(
        self,
        index: int,
        *,
        max_states: int = 131_072,
        max_work: int = 1_000_000,
        max_context_nodes: int | None = None,
        max_cache_entries: int | None = None,
        shared_cache: bool = True,
    ) -> None:
        self._index = require_integer(index, "A367620 index", 1)
        self.max_states = require_integer(max_states, "comma state budget", 1)
        self.max_work = require_integer(max_work, "comma work budget", 1)
        if type(shared_cache) is not bool:
            raise ValueError("comma shared-cache selection must be boolean")
        if max_context_nodes is not None:
            require_integer(max_context_nodes, "comma context nodes", 1)
        if max_cache_entries is not None:
            require_integer(max_cache_entries, "comma cache entries", 1)
        self.shared_cache = shared_cache
        self._cache_generation = (
            get_process_cache().generation if shared_cache else None
        )
        self.ledger = ResourceLedger(
            max_nodes=min(max_states, max_context_nodes or max_states),
            max_cache_entries=min(max_states, max_cache_entries or max_states),
        )
        self._lock = RLock()
        self._store: SourceCycleStore | None = None
        self._lease: SourceCycleLease | None = None
        self._value: int | None = None
        self._clock_stats: tuple[int, int, int] | None = None
        self._clock_stop: tuple[int, int, int, int, int, int, int] | None = None
        self._value_reservation: LedgerReservation | None = None
        self._decimal_reservation: LedgerReservation | None = None
        self._decimal_cut: DecimalSourceCut | CycleEntryCut | None = None
        self._cycle_entry = False
        self._decimal_view: DecimalView | None = None
        self._decimal_authority: tuple[object, ...] | None = None
        self._affine_tiles: OwnedMemo[int, int] | None = None
        self._entry_band: PackedEntryBand | None = None
        self._rational_band: RationalBandAction | None = None
        self._rational_refusal: int | None = None
        self._closed = False
        self._active_streams = 0

    @classmethod
    def from_cycle_entry(
        cls,
        cycles: int,
        offset: ScaledEntryOffset,
        *,
        max_states: int = 131_072,
        max_work: int = 1_000_000,
        shared_cache: bool = True,
    ) -> RankFreeCommaTerm | None:
        """Bind an in-sector compressed offset to the admitted source cycle."""
        cycles = require_integer(cycles, "source-cycle count", 0)
        if type(offset) is not ScaledEntryOffset:
            raise TypeError("compressed Entry requires a sourced offset")
        owner = cls(
            1, max_states=max_states, max_work=max_work, shared_cache=shared_cache
        )
        try:
            owner.require_certified_public_prefix()
            lease = owner._lease
            if lease is None:
                raise PermissionError("comma source admission disappeared")
            reservation = LedgerReservation(
                owner.ledger,
                owner.ledger.register("comma-decimal-cut", "comma_decimal_cut"),
            )
            owner._decimal_reservation = reservation
            reservation.reserve(entries=1, nodes=64 + (cycles.bit_length() + 63) // 64)
            issuer = lease.cycle_entry_cut
            cut = issuer(
                cycles,
                offset,
                charge_work=owner._charge,
                charge_bits=owner._charge_bits,
            )
            if cut is None:
                owner.close()
                return None
            if type(cut) is not CycleEntryCut:
                raise PermissionError("compressed Entry issuer returned a foreign cut")
            reservation.reserve(nodes=(cut.operand_bits + 63) // 64)
            cut.require_active()
            owner._decimal_cut = owner._decimal_view = cut
            owner._cycle_entry = True
            owner._decimal_authority = (
                lease,
                owner._index,
                id(cut),
                _decimal_coordinates(cut),
                id(cut),
                _decimal_coordinates(cut),
            )
            owner.ledger.bump(comma_keys.COMMA_DECIMAL_ADMISSIONS)
            return owner
        except BaseException:
            owner.close()
            raise

    @property
    def index(self) -> int:
        """Expose a literal index only when the query was issued with one."""
        if self._cycle_entry:
            raise ValueError("compressed Entry has no materialized literal index")
        return self._index

    def _require_open(self) -> None:
        if self._closed:
            raise RuntimeError("comma query owner is closed")

    def cache_generation_matches(self) -> bool:
        return (
            self._cache_generation is None
            or get_process_cache().generation == self._cache_generation
        )

    def _charge(self, amount: int = 1) -> None:
        used = self.ledger.counters.get(
            comma_keys.COMMA_WORK, 0
        ) + self.ledger.counters.get(comma_keys.COMMA_CERTIFICATE_WORK, 0)
        if type(amount) is not int or amount < 0:
            raise ValueError("comma work charge must be nonnegative")
        if amount > self.max_work - used:
            self.ledger.bump(comma_keys.COMMA_BUDGET_REFUSALS)
            raise ValueError("comma construction exceeds --max-comma-work")
        self.ledger.bump(comma_keys.COMMA_WORK, amount)

    def _charge_bits(self, bits: int) -> None:
        self.ledger.bump(comma_keys.COMMA_OPERAND_BIT_WORK, bits)

    def _validate_decimal_cut(self) -> None:
        cut, view, lease = self._decimal_cut, self._decimal_view, self._lease
        if (
            lease is None
            or cut is None
            or self._decimal_authority
            != (
                lease,
                self._index,
                id(cut),
                _decimal_coordinates(cut),
                id(view),
                _decimal_coordinates(view) if view is not None else (),
            )
        ):
            raise PermissionError("comma decimal cut lost its source binding")
        lease.require_active()
        if isinstance(cut, CycleEntryCut):
            cut.require_active()

    def _decimal_readout(self, *, rational: bool = False) -> DecimalView | None:
        """Retain one source-checked cut and its compact spatial receipt."""
        self._require_open()
        if self._decimal_cut is not None:
            self._validate_decimal_cut()
            self._charge()
            self.ledger.bump(comma_keys.COMMA_DECIMAL_REUSES)
            return self._decimal_view
        # The scalar path is cheaper for short values and keeps its tight
        # budget behavior. A compact readout also needs room to issue a cut.
        if (
            self._index.bit_length() < _MIN_SPATIAL_INDEX_BITS
            or self.max_work < 65_536
            or min(self.max_states, self.ledger.max_nodes or self.max_states) < 4096
            or self._value is not None
        ):
            return None
        self.require_certified_public_prefix()
        lease = self._lease
        if lease is None:
            raise PermissionError("comma decimal source admission disappeared")
        owner = self.ledger.register("comma-decimal-cut", "comma_decimal_cut")
        reservation = LedgerReservation(self.ledger, owner)
        nodes = (self._index.bit_length() + 127) // 64
        try:
            reservation.reserve(entries=1, nodes=32 + 8 * nodes)
        except BlockContextBudgetExceeded:
            reservation.close()
            return None
        try:
            cut: DecimalSourceCut | None = None
            if (
                rational
                and environ.get("NUMBER_COMPILER_ENABLE_COMMA_RATIONAL") == "1"
                and self._index.bit_length() in _RATIONAL_ENTRY_INDEX_BITS
                and self.max_work >= 500_000
            ):
                cut = lease.rational_cut(
                    self._index, charge_work=self._charge, charge_bits=self._charge_bits
                )
                if cut is None:
                    self.ledger.bump(comma_keys.COMMA_DECIMAL_RATIONAL_REFUSALS)
            if cut is None:
                cut = lease.decimal_cut(
                    self._index - 1,
                    charge_work=self._charge,
                    charge_bits=self._charge_bits,
                )
            view: DecimalView | None
            if isinstance(cut, RationalEntryCut):
                view = cut
                reservation.reserve(nodes=(cut.operand_bits + 63) // 64)
            elif isinstance(cut, EntryOffsetCut):
                view = cut
                if cut.cut.bit_length() + cut.multiplier.bit_length() <= _COLLAR_BITS:
                    self._charge()
                    self._charge_bits(
                        cut.cut.bit_length() + cut.multiplier.bit_length()
                    )
                    collar = DecimalCollar.create(
                        cut.coefficient,
                        cut.exponent,
                        cut.multiplier * cut.cut + cut.beta,
                        max_operand_bits=_COLLAR_BITS,
                    )
                    if collar is not None:
                        view = collar
            else:
                view = DecimalCollar.create(
                    cut.coefficient,
                    cut.exponent,
                    cut.correction,
                    max_operand_bits=_COLLAR_BITS,
                )
            edge_nodes = (
                len(view.low) + len(view.high) if isinstance(view, DecimalCollar) else 0
            )
            reservation.reserve(nodes=edge_nodes)
            reservation.release(nodes=6 * nodes)
            lease.require_active()
        except BaseException:
            reservation.close()
            raise
        self._decimal_authority = (
            lease,
            self._index,
            id(cut),
            _decimal_coordinates(cut),
            id(view),
            _decimal_coordinates(view) if view is not None else (),
        )
        self._decimal_reservation, self._decimal_cut, self._decimal_view = (
            reservation,
            cut,
            view,
        )
        if view is not None:
            self.ledger.bump(comma_keys.COMMA_DECIMAL_ADMISSIONS)
        if isinstance(view, RationalEntryCut):
            self.ledger.bump(comma_keys.COMMA_DECIMAL_RATIONAL_ADMISSIONS)
        return view

    def certificate_status(self) -> dict[str, object]:
        """Report registration without opening the package or admitting a query."""
        with self._lock:
            self._require_open()
            admission = registered_source_cycle_release()
            if self._lease is not None:
                self._lease.require_active()
            if admission is None:
                return {
                    "certificate_report_version": 3,
                    "status": "unknown",
                    "runtime_verified": False,
                    "isabelle_instance_checked": False,
                    "reason": "no kernel-admitted global comma future is registered",
                }
            return {
                "certificate_report_version": 3,
                "status": "available",
                "certificate_id": admission.contract_id,
                "certificate_sha256": admission.artifact_sha256,
                "runtime_verified": self._lease is not None,
                "isabelle_instance_checked": True,
                "proof_scope": "global_decimal_root_future_safety",
                "proof_session_id": admission.instance_id,
                "proof_theorem_id": admission.theorem_id,
                "coverage": "all_positive_indices",
            }

    def require_certified_public_prefix(self) -> None:
        self._require_certified_query(self._index)

    def _require_certified_query(self, index: int) -> None:
        with self._lock:
            self._require_open()
            if self._lease is not None:
                self._lease.require_active()
                self._charge_certificate()
                return
            if registered_source_cycle_release() is None:
                raise UnresolvedSequenceTerm(
                    index,
                    0,
                    "rank-free-release-unregistered",
                    "no kernel-admitted global comma future is registered",
                )
            if not self.cache_generation_matches():
                raise PermissionError("stale comma query owner after cache reset")
            store = SourceCycleStore(self.ledger, shared_cache=self.shared_cache)
            try:
                lease = store.load_registered(charge_work=self._charge)
                self._charge_certificate()
                if not self.cache_generation_matches():
                    raise PermissionError("stale comma query owner after cache reset")
                lease.require_active()
            except BaseException:
                store.close()
                raise
            self._store, self._lease = store, lease

    def _charge_certificate(self) -> None:
        used = self.ledger.counters.get(
            comma_keys.COMMA_WORK, 0
        ) + self.ledger.counters.get(comma_keys.COMMA_CERTIFICATE_WORK, 0)
        if used >= self.max_work:
            self.ledger.bump(comma_keys.COMMA_BUDGET_REFUSALS)
            self.ledger.bump(comma_keys.COMMA_CERTIFICATE_BUDGET_REFUSALS)
            raise BlockContextBudgetExceeded("comma certificate work budget exceeded")
        self.ledger.bump(comma_keys.COMMA_CERTIFICATE_WORK)
        self.ledger.bump(comma_keys.COMMA_GLOBAL_RELEASE_PREFIX_ADMISSIONS)

    def branch(self, index: int) -> int:
        """Read the one-based physical fork choice of the admitted source-20 path."""
        index = require_integer(index, "comma fork index", 1)
        if self._cycle_entry:
            raise ValueError("compressed Entry does not select a fork index")
        with self._lock:
            self._require_certified_query(index)
            lease = self._lease
            if lease is None:
                raise PermissionError("rank-free comma admission disappeared")
            return lease.branch(
                index, charge_work=self._charge, charge_bits=self._charge_bits
            )

    def resolve_index(self, *, collect_clock: bool = False) -> int:
        with self._lock:
            self._require_open()
            if self._cycle_entry:
                raise ValueError("compressed Entry cannot materialize an index")
            self.ledger.bump(comma_keys.COMMA_WRITER_COMPLETIONS, 0)
            self.ledger.bump(comma_keys.COMMA_RESOLVED_VALUE_HITS, 0)
            self.require_certified_public_prefix()
            lease = self._lease
            if lease is None:
                raise PermissionError("rank-free comma admission disappeared")
            lease.require_active()
            if self._value is not None and (
                not collect_clock or self._clock_stats is not None
            ):
                self.ledger.bump(comma_keys.COMMA_RESOLVED_VALUE_HITS)
                return self._value

            # These are writer-group units, not the legacy image-action counts:
            # complete cycles and residual steps within each represented
            # non-scalar fragment, plus strict scalar/fork edges. Only the
            # requested prefix is visited; ordinary nth queries do not scan it.
            cycles = prefix = seams = represented = 0

            def visit(fragment: PhysicalFragment | None, steps: int) -> None:
                nonlocal cycles, prefix, seams, represented
                self._charge(1)
                self._charge_bits(steps.bit_length() + 8)
                represented += steps
                if fragment is None or fragment.strict_increment is not None:
                    seams += steps
                else:
                    transfer = cycle_transfer(fragment.leading, fragment.source % 10)
                    whole, residual = divmod(steps, transfer.period)
                    cycles += whole
                    prefix += residual

            stop_details: tuple[int, int, int, int, int, int, int] | None = None

            def observe_stop(observation: SourceStopObservation) -> None:
                nonlocal stop_details
                if type(observation) is not SourceStopObservation:
                    raise PermissionError("source-cycle clock returned a foreign stop")
                self._charge(1)
                stop_details = (
                    observation.source,
                    observation.terminal,
                    observation.duration,
                    observation.cut_offset,
                    observation.elapsed_decades,
                    observation.stop_exponent,
                    observation.fork_digit,
                )
                self._charge_bits(sum(part.bit_length() for part in stop_details))

            if (
                not collect_clock
                and self._decimal_cut is not None
                and not isinstance(self._decimal_cut, CycleEntryCut)
            ):
                self._validate_decimal_cut()
                self._charge_bits(4 * self._decimal_cut.exponent + 1)
                value = self._decimal_cut.value()
            else:
                value = lease.nth(
                    self._index - 1,
                    charge_work=self._charge,
                    charge_bits=self._charge_bits,
                    visit=visit if collect_clock else None,
                    observe_stop=observe_stop if collect_clock else None,
                )
            lease.require_active()
            if collect_clock and represented != self._index - 1:
                raise ArithmeticError(
                    "weighted clock prefix lost represented transitions"
                )
            if self._value is not None:
                if self._value != value:
                    raise PermissionError(
                        "rank-free cached query changed during clock evaluation"
                    )
            else:
                owner = self.ledger.register(
                    "rank-free-comma-value", "comma_query_value"
                )
                reservation = LedgerReservation(self.ledger, owner)
                try:
                    reservation.reserve(
                        entries=1, nodes=max(1, (value.bit_length() + 63) // 64)
                    )
                    lease.require_active()
                except BaseException:
                    reservation.close()
                    raise
                self._value_reservation, self._value = reservation, value
            if collect_clock:
                stats_reservation = self._value_reservation
                if stats_reservation is None:
                    raise PermissionError("rank-free value reservation disappeared")
                if stop_details is None:
                    raise ArithmeticError("weighted clock has no first-stop receipt")
                stats_nodes = 1 + sum(
                    max(1, (part.bit_length() + 63) // 64)
                    for part in (cycles, prefix, seams, *stop_details)
                )
                stats_reservation.reserve(nodes=stats_nodes)
                try:
                    lease.require_active()
                except BaseException:
                    stats_reservation.release(nodes=stats_nodes)
                    raise
                self._clock_stats = (cycles, prefix, seams)
                self._clock_stop = stop_details
                self.ledger.bump(comma_keys.COMMA_PHASE_CYCLES, cycles)
                self.ledger.bump(comma_keys.COMMA_PHASE_PREFIX_TRANSITIONS, prefix)
                self.ledger.bump(comma_keys.COMMA_SCALAR_SEAM_STEPS, seams)
            self.ledger.bump(comma_keys.COMMA_WRITER_COMPLETIONS)
            return value

    def materialize(self, *, max_bits: int | None = None) -> int:
        if max_bits is not None:
            require_integer(max_bits, "output bit cap", 0)
        with self._lock:
            value = self.resolve_index()
            if max_bits is not None and value.bit_length() > max_bits:
                raise ValueError(f"output exceeds --max-output-bits ({max_bits})")
            return value

    def width(self) -> int:
        with self._lock:
            view = self._decimal_readout(rational=True)
            if isinstance(view, DecimalCollar):
                return view.width
            if isinstance(view, (EntryOffsetCut, RationalEntryCut, CycleEntryCut)):
                return view.exponent + 1
            value = self.resolve_index()
            self._charge_bits(3 * value.bit_length())
            return decimal_sector(value).exponent + 1

    def digit(self, position: int) -> int:
        return self.read_digit_band(position, 1)[0]

    def read_digit_band(self, start: int, count: int) -> tuple[int, ...]:
        """Return one bounded units-first physical band, zero extended."""
        start = require_integer(start, "digit coordinate", 0)
        count = require_integer(
            count, "decimal band width", 1, self.ledger.max_nodes or self.max_states
        )
        with self._lock:
            view = self._decimal_readout(rational=True)
            packed = (
                read_rational_action(self, view, start, count)
                if isinstance(view, RationalEntryCut)
                else read_entry_band(self, view, start, count)
            )
            if packed is not None:
                return packed
            kernel = native_decimal_kernel() if view is not None else None
            if kernel is None and isinstance(view, RationalEntryCut):
                wide = read_wide_rational_band(self, view, start, count)
                if wide is not None:
                    return wide
            if kernel is not None and view is not None:
                if count == 16 and start % 16 == 0:
                    try:
                        return cast(
                            "tuple[int, ...]",
                            kernel.unpack_word(
                                native_decimal_word(self, view, start, kernel)
                            ),
                        )
                    except NativeTileScratchRefusal:
                        self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                else:
                    reservation = self._decimal_reservation
                    if reservation is None:
                        raise PermissionError("comma decimal cut has no reservation")
                    try:
                        reservation.reserve(nodes=3 * count)
                    except BlockContextBudgetExceeded:
                        pass
                    else:
                        try:
                            try:
                                return native_decimal_band(
                                    self, view, start, count, kernel
                                )
                            except NativeTileScratchRefusal:
                                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                        finally:
                            reservation.release(nodes=3 * count)
            if isinstance(view, DecimalCollar):
                if count == 1:
                    return (view.digit(start),)
                if count == 16:
                    word = view.packed16(start)
                    self.ledger.bump(comma_keys.COMMA_DECIMAL_PACKED_BANDS)
                    return unpack_decimal_word(word)
                if count < 16:
                    return view.band(start, count)
                reservation = self._decimal_reservation
                if reservation is None:
                    raise PermissionError("comma decimal run has no reservation")
                reservation.reserve(nodes=3 * count)
                try:
                    self._charge((count + 15) // 16)
                    return view.band(start, count)
                finally:
                    reservation.release(nodes=3 * count)
            if isinstance(view, (EntryOffsetCut, RationalEntryCut, CycleEntryCut)):
                return self._read_affine_band(view, start, count)
            if self._decimal_cut is not None:
                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
            value = self.resolve_index()
            self._charge_bits(3 * value.bit_length())
            available = min(count, decimal_sector(value).exponent + 1 - start)
            if available <= 0:
                return (0,) * count
            tail = value // 10**start % 10**available
            digits = tuple(iter_digits_lsd(tail, 10))
            return digits + (0,) * (count - len(digits))

    def _read_affine_band(
        self,
        view: EntryOffsetCut | RationalEntryCut | CycleEntryCut,
        start: int,
        count: int,
    ) -> tuple[int, ...]:
        tiles = self._affine_tiles if count == 16 else None
        if count == 16 and tiles is None:
            owner = self.ledger.register(
                "comma-affine-decimal-tiles", "comma_decimal_tiles"
            )
            tiles = self._affine_tiles = OwnedMemo(self.ledger, owner)
        if tiles is not None:
            cached = tiles.get(start)
            if cached is not None:
                self.ledger.bump(comma_keys.COMMA_DECIMAL_AFFINE_TILE_HITS)
                return unpack_decimal_word(cached)
        reservation = self._decimal_reservation
        if reservation is None:
            raise PermissionError("comma decimal affine cut has no reservation")
        bits = (
            view.cut.bit_length()
            if isinstance(view, EntryOffsetCut)
            else view.operand_bits
            if isinstance(view, RationalEntryCut)
            else view.offset.coefficient.bit_length()
            + view.offset.exponent.bit_length()
            + abs(view.offset.collar).bit_length()
            + view.multiplier.bit_length()
        )
        work_nodes = 8 + 4 * ((bits + 63) // 64) + count
        reservation.reserve(nodes=work_nodes)
        try:
            result = tuple(
                digit
                for offset in range(0, count, 16)
                for digit in self._affine_word(
                    view, start + offset, min(16, count - offset)
                )
            )

        finally:
            reservation.release(nodes=work_nodes)
        self._validate_decimal_cut()
        if isinstance(view, EntryOffsetCut):
            self.ledger.bump(comma_keys.COMMA_DECIMAL_AFFINE_BANDS)
        if (
            tiles is not None
            and len(tiles) < _AFFINE_TILE_CAPACITY
            and start <= view.exponent
        ):
            try:
                tiles[start] = sum(digit << (4 * i) for i, digit in enumerate(result))
            except BlockContextBudgetExceeded:
                pass
        return result

    def _affine_word(
        self,
        view: EntryOffsetCut | RationalEntryCut | CycleEntryCut,
        start: int,
        count: int,
    ) -> tuple[int, ...]:
        if isinstance(view, RationalEntryCut):
            return view.word(
                start,
                count,
                charge_work=self._charge,
                charge_bits=self._charge_bits,
                report=self.ledger.bump,
            )
        return view.word(
            start, count, charge_work=self._charge, charge_bits=self._charge_bits
        )

    def render_decimal(self, *, max_bits: int) -> str | None:
        """Bulk-render an admitted run when its output bound is decisive."""
        require_integer(max_bits, "output bit cap", 0)
        with self._lock:
            view = self._decimal_readout(rational=True)
            if view is None:
                return None
            width = view.width if isinstance(view, DecimalCollar) else view.exponent + 1
            if (width - 1) * 332192 // 100000 + 1 > max_bits:
                raise ValueError(f"output exceeds --max-output-bits ({max_bits})")
            kernel = native_decimal_kernel()
            if (
                not isinstance(view, (DecimalCollar, CycleEntryCut, RationalEntryCut))
                and kernel is None
            ) or width * 332193 // 100000 + 1 > max_bits:
                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                return None
            reservation = self._decimal_reservation
            if reservation is None:
                raise PermissionError("comma decimal run has no reservation")
            nodes = 8 + 4 * ((width + 7) // 8)
            try:
                reservation.reserve(nodes=nodes)
            except BlockContextBudgetExceeded:
                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                return None
            try:
                self._charge((width + 15) // 16)
                band = issued_entry_band(self, view)
                if band is not None:
                    result = band.render()
                elif isinstance(view, RationalEntryCut):
                    result = bytes(
                        48 + digit for digit in rational_action_digits(self, width)
                    )[::-1].decode("ascii")
                elif isinstance(view, DecimalCollar):
                    result = view.decimal_bytes(max_digits=width).decode("ascii")
                else:
                    if kernel is None:
                        digits = self._read_affine_band(view, 0, width)
                        output = bytes(48 + digit for digit in reversed(digits))
                    else:
                        chunks: list[bytes] = []
                        for start in range(0, width, 16):
                            count = min(16, width - start)
                            try:
                                word = native_decimal_word(self, view, start, kernel)
                            except NativeTileScratchRefusal:
                                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                                digits = self._read_affine_band(view, start, count)
                                chunks.append(
                                    bytes(48 + digit for digit in reversed(digits))
                                )
                            else:
                                chunks.append(kernel.render_word(word, count))
                        output = b"".join(reversed(chunks))
                    result = output.decode("ascii")
                self._validate_decimal_cut()
            finally:
                reservation.release(nodes=nodes)
            self.ledger.bump(comma_keys.COMMA_DECIMAL_RENDER_DIGITS, width)
            return result

    def clock(self) -> dict[str, int]:
        """Describe the represented writer prefix and its scalar destination.

        Cycle and residual counts decompose each visited weighted fragment;
        seam steps count strict scalar fragments and selected Fork edges. These
        units describe this writer's grouping, not legacy image-action counts.
        The writer stop and cut fields describe the last segment containing the
        requested value, with physical steps measured from that segment's source.
        """
        with self._lock:
            value = self.resolve_index(collect_clock=True)
            self._charge_bits(3 * value.bit_length())
            sector = decimal_sector(value)
            stats = self._clock_stats
            stop = self._clock_stop
            if stats is None or stop is None:
                raise ArithmeticError("weighted clock statistics were not retained")
            cycles, prefix, seams = stats
            source, terminal, duration, offset, decades, exponent, fork_digit = stop
            return {
                "writer_source": source,
                "writer_first_stop": terminal,
                "writer_stop_steps": duration,
                "writer_cut_steps": offset,
                "writer_elapsed_decades": decades,
                "writer_stop_exponent": exponent,
                "writer_fork_digit": fork_digit,
                "represented_transitions": self._index - 1,
                "phase_cycles": cycles,
                "phase_prefix_transitions": prefix,
                "seam_steps": seams,
                "leading_digit": sector.leading,
                "digit_phase": sector.digit,
                "headroom": sector.headroom,
            }

    def tropical(self) -> dict[str, int | str]:
        with self._lock:
            value = self.resolve_index()
            self._charge_bits(3 * value.bit_length())
            return sector_tropical(decimal_sector(value))

    def iter_digits(self) -> Generator[int, None, None]:
        """Stream LSD-first and revoke the stream on process-cache reset."""

        def source() -> Generator[int, None, None]:
            with self._lock:
                self._require_open()
                initialize_output_stream_metrics(self.ledger, "comma_stream")
                view = self._decimal_readout(rational=True)
                cache = get_process_cache() if self.shared_cache else None
                generation = cache.generation if cache is not None else None

                def workspace(slots: int, bits: int) -> None:
                    for name, current in (
                        ("comma_stream_workspace_peak_slots", slots),
                        ("comma_stream_workspace_peak_integer_bits", bits),
                    ):
                        peak = self.ledger.counters.get(name, 0)
                        if current > peak:
                            self.ledger.bump(name, current - peak)

                band = issued_entry_band(self, view)
                kernel = (
                    native_decimal_kernel()
                    if view is not None and band is None
                    else None
                )
                if band is not None:
                    stream = band.stream(self._charge)
                elif isinstance(view, RationalEntryCut):
                    stream = rational_action_digits(self, view.exponent + 1)
                elif kernel is not None and view is not None:

                    def native_stream() -> Generator[int, None, None]:
                        width = (
                            view.width
                            if isinstance(view, DecimalCollar)
                            else view.exponent + 1
                        )
                        for start in range(0, width, 16):
                            count = min(16, width - start)
                            try:
                                digits = native_decimal_band(
                                    self, view, start, count, kernel
                                )
                            except NativeTileScratchRefusal:
                                self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                                if isinstance(view, DecimalCollar):
                                    digits = view.band(start, count)
                                else:
                                    digits = self._read_affine_band(view, start, count)
                            yield from digits

                    stream = native_stream()
                elif isinstance(view, DecimalCollar):
                    self._charge((view.width + 15) // 16)
                    stream = view.iter_digits()
                elif isinstance(view, CycleEntryCut):

                    def scalar_stream() -> Generator[int, None, None]:
                        for start in range(0, view.exponent + 1, 16):
                            yield from self._read_affine_band(
                                view, start, min(16, view.exponent + 1 - start)
                            )

                    stream = scalar_stream()
                else:
                    if view is not None:
                        self.ledger.bump(comma_keys.COMMA_DECIMAL_FALLBACKS)
                    stream = iter_digits_lsd(
                        self.resolve_index(),
                        10,
                        charge=self._charge,
                        charge_bits=self._charge_bits,
                        observe_workspace=workspace,
                    )
                self._active_streams += 1
            try:
                while True:
                    with self._lock:
                        self._require_open()
                        if self._lease is None:
                            raise PermissionError(
                                "rank-free comma admission disappeared"
                            )
                        if cache is not None and cache.generation != generation:
                            raise ValueError(
                                "stale comma stream admission after cache reset"
                            )
                        if (
                            isinstance(
                                view, (DecimalCollar, CycleEntryCut, RationalEntryCut)
                            )
                            or kernel is not None
                        ):
                            self._validate_decimal_cut()
                        else:
                            self._lease.require_active()
                        try:
                            digit = next(stream)
                        except StopIteration:
                            break
                    yield digit
            finally:
                with self._lock:
                    try:
                        stream.close()
                    finally:
                        self._active_streams -= 1

        return measured_output_stream(self.ledger, "comma_stream", source)

    def close(self) -> None:
        with self._lock:
            if self._closed:
                return
            if self._active_streams:
                raise RuntimeError("cannot close comma during a digit stream")
            self._closed = True
            self._value = None
            self._clock_stats = None
            self._clock_stop = None
            self._decimal_view = self._decimal_cut = self._decimal_authority = None
            self._entry_band = None
            self._rational_band = self._rational_refusal = None
            if self._affine_tiles is not None:
                self._affine_tiles.dispose()
                self._affine_tiles = None
            if self._decimal_reservation is not None:
                self._decimal_reservation.close()
                self._decimal_reservation = None
            if self._value_reservation is not None:
                self._value_reservation.close()
                self._value_reservation = None
            if self._store is not None:
                self._store.close()
            self._store = None
            self._lease = None

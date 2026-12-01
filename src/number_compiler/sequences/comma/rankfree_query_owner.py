"""Public source-20 query owner backed by the admitted indexed cycle."""

from __future__ import annotations

from collections.abc import Generator
from threading import RLock

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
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
from number_compiler.sequences.comma.source_cycle_store import (
    SourceCycleLease,
    SourceCycleStore,
    registered_source_cycle_release,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    SourceStopObservation,
)
from number_compiler.sequences.comma.source_sector_candidate import PhysicalFragment

__all__ = ["RankFreeCommaTerm"]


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
        self.index = require_integer(index, "A367620 index", 1)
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
        self._closed = False
        self._active_streams = 0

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
        self._require_certified_query(self.index)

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

            value = lease.nth(
                self.index - 1,
                charge_work=self._charge,
                charge_bits=self._charge_bits,
                visit=visit if collect_clock else None,
                observe_stop=observe_stop if collect_clock else None,
            )
            lease.require_active()
            if collect_clock and represented != self.index - 1:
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
            value = self.resolve_index()
            self._charge_bits(3 * value.bit_length())
            return decimal_sector(value).exponent + 1

    def digit(self, position: int) -> int:
        require_integer(position, "digit coordinate", 0)
        with self._lock:
            value = self.resolve_index()
            self._charge_bits(3 * value.bit_length())
            if position > decimal_sector(value).exponent:
                return 0
            divisor: int = pow(10, position)
            return value // divisor % 10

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
                "represented_transitions": self.index - 1,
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
                value = self.resolve_index()
                cache = get_process_cache() if self.shared_cache else None
                generation = cache.generation if cache is not None else None
                self._active_streams += 1

                def workspace(slots: int, bits: int) -> None:
                    for name, current in (
                        ("comma_stream_workspace_peak_slots", slots),
                        ("comma_stream_workspace_peak_integer_bits", bits),
                    ):
                        peak = self.ledger.counters.get(name, 0)
                        if current > peak:
                            self.ledger.bump(name, current - peak)

                stream = iter_digits_lsd(
                    value,
                    10,
                    charge=self._charge,
                    charge_bits=self._charge_bits,
                    observe_workspace=workspace,
                )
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
            if self._value_reservation is not None:
                self._value_reservation.close()
                self._value_reservation = None
            if self._store is not None:
                self._store.close()
            self._store = None
            self._lease = None

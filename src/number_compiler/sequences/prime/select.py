"""Source-derived finite prime rank/select over the canonical wheel count DAG.

A query shares factor discovery and all ranks. No parent wheel gap cycle or
candidate bitmap is constructed. Factor-stage growth is explicit, bounded work;
this is not a claim of logarithmic source discovery for unbounded prime queries.
"""

from __future__ import annotations

from bisect import bisect_left
from contextlib import ExitStack, closing
from dataclasses import dataclass
from enum import Enum
from itertools import islice
from math import isqrt, log
from os import urandom
from typing import TYPE_CHECKING, Final, Literal

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_tuple,
    require_integer,
)
from number_compiler.resources.metric_keys import prime as _prime_keys
from number_compiler.resources.process_cache import (
    MISSING,
    CacheLease,
    CacheStats,
    get_process_cache,
)
from number_compiler.sequences.prime import balanced_count
from number_compiler.sequences.prime.coprime_rank import (
    MAX_SHARED_FACTOR_STAGES,
    CoprimeRankDAG,
)
from number_compiler.sequences.prime.factor_source import CachedPrimePrefixCapability
from number_compiler.sequences.prime.ordered_rank import (
    ORDERED_WHEEL_210_FACTORS,
    ORDERED_WHEEL_210_RESIDUES,
)

if TYPE_CHECKING:
    from number_compiler.sequences.prime.balanced_valley import BalancedValleyBand
    from number_compiler.sequences.prime.partial_successor_image import (
        PrimePartialSuccessorQuery,
    )

_PRIME_CACHE_NAMESPACE = "prime.coprime-rank"
_PRIME_CACHE_VERSION: Final[str] = "positive-integers-least-survivor-v1"
_PRIME_CACHE_ISSUER = urandom(32)
_PRIME_CACHE_RECORD_ISSUER = object()
_PRIME_CACHE_SOURCE = (
    "positive-integers",
    "consecutive-prime-prefix",
    _PRIME_CACHE_ISSUER,
)
_PREFIX_KEY = ("admitted-prefix",)
_WEIGHTED_INTERVAL_KEY: Final[str] = "weighted-interval-v1"
_SHORT_SCAN_MIN_START: Final = 10_000
_SHORT_SCAN_MAX_RELATIVE_INDEX: Final = 128
_SHORT_SCAN_MAX_INITIAL_ODD_WINDOW: Final = 1024


class RankPivotMode(Enum):
    """Internal selection controls for matched exact-rank measurements."""

    BISECTION = "bisection"
    GUARDED = "guarded"


class RankPivotReason(Enum):
    DENSITY = _prime_keys.PRIME_PIVOT_DENSITY
    INTERPOLATION = _prime_keys.PRIME_PIVOT_INTERPOLATION
    FORCED_MIDPOINT = _prime_keys.PRIME_PIVOT_FORCED_MIDPOINT
    SMALL_MIDPOINT = _prime_keys.PRIME_PIVOT_SMALL_MIDPOINT
    LARGE_MIDPOINT = _prime_keys.PRIME_PIVOT_LARGE_MIDPOINT
    INITIAL_SMALL = _prime_keys.PRIME_PIVOT_INITIAL_SMALL


@dataclass(frozen=True, slots=True)
class PrimeRankSelectMetrics:
    block_compilations: int
    projection_work: int
    max_block_length: int
    leaf_length: int
    expansion_rounds: int
    descent_rounds: int
    dag_states: int = 0
    cache_hits: int = 0
    factor_stages: int = 0
    discovery_queries: int = 0
    peak_pending_frames: int = 0
    retained_entries: int = 0
    arithmetic_bit_work: int = 0
    parent_gap_positions_materialized: int = 0
    shared_cache_hits: int = 0
    shared_cache_misses: int = 0
    shared_cache_entries: int | None = None
    shared_cache_bytes: int | None = None
    shared_cache_evictions: int = 0
    shared_cache_bypasses: int = 0
    shared_cache_publications: int = 0
    admission_work: int = 0
    scheduler_work: int | None = None
    scheduler_allocations: int | None = None
    scheduler_counters: tuple[tuple[str, int], ...] = ()
    innovation_collapses: int = 0
    innovation_stages: int = 0
    native_work: int | None = None
    native_peak_rows: int | None = None


def _validate_cached_prefix(
    payload: object,
) -> tuple[int, tuple[object, ...], int, int]:
    """Validate the issued manifest header; demanded factors are admitted lazily."""
    if not is_object_tuple(payload) or len(payload) != 3:
        raise RuntimeError("invalid shared prime prefix manifest")
    if type(payload) is not tuple:
        raise RuntimeError("invalid shared prime prefix manifest")
    covered_root: object = payload[0]
    raw_factors: object = payload[1]
    state_count: object = payload[2]
    if (
        type(covered_root) is not int
        or covered_root < 2
        or not is_object_tuple(raw_factors)
        or type(raw_factors) is not tuple
        or not raw_factors
        or len(raw_factors) > MAX_SHARED_FACTOR_STAGES
        or type(state_count) is not int
        or state_count < 0
    ):
        raise RuntimeError("invalid shared prime prefix manifest")
    factor_items: list[object] = []
    for factor in raw_factors:
        factor_items.append(factor)
    factors = tuple(factor_items)
    first_factor = factors[0]
    last_factor = factors[-1]
    if (
        type(first_factor) is not int
        or type(last_factor) is not int
        or first_factor != 2
        or last_factor > covered_root
    ):
        raise RuntimeError("invalid shared prime prefix manifest")
    return covered_root, factors, state_count, 1


class PrimePrefixRank:
    """Admit a horizon by discovering its consecutive prime factor prefix.

    Start with the prime 2. If the current wheel has a survivor > 1 below the
    desired square root, its least such survivor is prime: a composite survivor
    has a smaller prime divisor which would also survive. Appending that value
    preserves consecutive-prefix completeness. Phi(root,k)=1 proves coverage.
    """

    def __init__(
        self,
        *,
        max_states: int,
        max_work: int,
        max_stages: int,
        shared_cache: bool = False,
        _weighted: bool = False,
        _fused_masks: bool = False,
        _balanced: bool = False,
        _balanced_segmented: bool = True,
        _balanced_strict: bool = False,
        _balanced_terminal_cache: tuple[int, int] = (0, 0),
    ) -> None:
        if type(max_stages) is not int or max_stages < 1:
            raise ValueError("prime stage budget must be a positive integer")
        self.max_stages = max_stages
        self._weighted = _weighted
        self._fused_masks = _fused_masks
        self._balanced = _balanced
        self._balanced_segmented = _balanced_segmented
        self._balanced_strict = _balanced_strict
        self._balanced_terminal_cache = _balanced_terminal_cache
        self._balanced_owner: balanced_count.BalancedCountOwner | None = None
        if type(shared_cache) is not bool:
            raise TypeError("prime shared-cache flag must be a boolean")
        self._lease: CacheLease | None = None
        self._cache_start: CacheStats | None = None
        self._imported_states = 0
        self._cached_factors: tuple[object, ...] = (2,)
        self._cached_covered_root = 2
        self._cached_validated_count = 1
        self.admission_work = 0
        self._weighted_interval_cache_enabled = (
            _weighted
            and max_states == 131_072
            and max_work == 1_000_000
            and max_stages == 4096
        )
        factors: tuple[object, ...] = (2,)
        covered_root, validation_work = 2, 0
        cached_manifest_found = False
        if shared_cache and not _balanced:
            lease = get_process_cache().acquire(
                _PRIME_CACHE_NAMESPACE, _PRIME_CACHE_VERSION, _PRIME_CACHE_SOURCE
            )
            self._lease = lease
            self._cache_start = lease.stats()
            try:
                cached = lease.get_issued(
                    _PREFIX_KEY, _PRIME_CACHE_RECORD_ISSUER, MISSING
                )
                if cached is not MISSING:
                    cached_manifest_found = True
                    covered_root, factors, self._imported_states, validation_work = (
                        _validate_cached_prefix(cached)
                    )
                    self._cached_factors = factors
                    self._cached_covered_root = covered_root
            except BaseException:
                lease.close()
                self._lease = None
                raise
        dag: CoprimeRankDAG | None = None
        cached_prefix_capability: CachedPrimePrefixCapability | None = None
        try:
            dag = CoprimeRankDAG(
                (2,),
                max_states=max_states,
                max_work=max_work,
                # If the prior query needed more states than this request
                # admits, execute locally.  This makes a large warm query fail
                # at the same boundary while allowing a genuinely smaller one.
                shared_lease=(
                    self._lease if self._imported_states <= max_states else None
                ),
                cache_import_issuer=(
                    _PRIME_CACHE_RECORD_ISSUER if shared_cache else None
                ),
            )
            dag.charge_many(validation_work)
            if cached_manifest_found:
                cached_prefix_capability = dag.issue_cached_prefix_capability(
                    self._cached_factors, _PRIME_CACHE_RECORD_ISSUER
                )
            self.admission_work = validation_work
        except BaseException:
            try:
                if dag is not None:
                    dag.close()
            finally:
                if self._lease is not None:
                    self._lease.close()
                    self._lease = None
            raise
        self.dag = dag
        self.covered_root = 2
        self._committed_covered_root = 2
        self._covered_factor_authority = self.dag.factor_source_identity()
        self._cached_prefix_capability = cached_prefix_capability
        self._covered_factor_count = self.dag.factor_count
        self._covered_last_factor = self.dag.last_factor
        self._coverage_publishable = True
        self.discovery_queries = 0
        self._pending_phase_seam: int | None = None
        self._partial_query: PrimePartialSuccessorQuery | None = None

    @property
    def partial_successor_query(self) -> PrimePartialSuccessorQuery | None:
        """Read the exact query child without exposing an untyped slot."""
        from number_compiler.sequences.prime.partial_successor_image import (
            PrimePartialSuccessorQuery,
        )

        query = self._partial_query
        if query is not None and type(query) is not PrimePartialSuccessorQuery:
            raise RuntimeError("prime query contains another image owner")
        return query

    def _admit_cached_factors(self, root: int) -> None:
        """Import only the prefix required by this request's square-root bound."""
        self._coverage_publishable = False
        if (
            root >= self._cached_covered_root
            and self.dag.max_states is not None
            and self._imported_states > self.dag.max_states
        ):
            # Reusing the complete covered horizon also admits its recorded
            # recurrence footprint. Smaller horizons instead import a strict
            # prefix and construct their demanded Phi states locally.
            raise ValueError("prime state budget exceeded (--max-prime-states)")
        root = min(root, self._cached_covered_root)
        required = self.dag.factor_count
        while required < len(self._cached_factors):
            factor = self._cached_factors[required]
            if type(factor) is not int:
                raise RuntimeError("invalid shared prime prefix manifest")
            if required >= self._cached_validated_count:
                self.dag.charge()
                self.admission_work += 1
                previous = self._cached_factors[required - 1]
                if type(previous) is not int or factor <= previous:
                    raise RuntimeError("invalid shared prime prefix manifest")
                self._cached_validated_count = required + 1
            if factor > root:
                break
            required += 1
        if required > self.max_stages:
            raise ValueError("prime stage budget exceeded (--max-prime-stages)")
        capability = self._cached_prefix_capability
        if required > self.dag.factor_count and capability is None:
            raise RuntimeError("cached prime prefix has no import capability")
        for _ in range(self.dag.factor_count, required):
            if capability is None:
                raise RuntimeError("cached prime prefix has no import capability")
            self.dag.append_next_cached_prefix_factor(capability)
            self.admission_work += 1
        self.covered_root = max(self.covered_root, root)
        self._committed_covered_root = self.covered_root
        self._covered_factor_authority = self.dag.factor_source_identity()
        self._covered_factor_count = self.dag.factor_count
        self._covered_last_factor = self.dag.last_factor
        self._coverage_publishable = True

    def cover(self, high: int) -> None:
        if (
            type(self.covered_root) is not int
            or self.covered_root != self._committed_covered_root
        ):
            raise RuntimeError("prime prefix coverage is incomplete")
        self.dag.charge(high.bit_length())
        root = isqrt(high)
        if root <= self.covered_root:
            return
        if self.covered_root < self._cached_covered_root:
            self._admit_cached_factors(root)
            if root <= self.covered_root:
                return
        # The admitted prefix manifest is the reusable result of source
        # discovery. Publishing every internal discovery rank adds cold latency
        # and retains states that a warm query never consumes.
        self._coverage_publishable = False
        first_seam_validated = False
        pending_seam = self._pending_phase_seam
        if pending_seam is not None:
            if pending_seam != self.dag.last_factor:
                raise RuntimeError("pending prime phase seam lost its source endpoint")
            self._validate_phase_successor_seam(pending_seam)
            self._pending_phase_seam = None
            first_seam_validated = True
        with self.dag.suspend_shared_publication():
            while True:
                prime, examined, complete = self.dag.advance_verified_phase_lane(
                    root, max_stages=self.max_stages
                )
                self.discovery_queries += examined
                if complete:
                    self._commit_covered_root(root)
                    return
                if prime is not None:
                    if not first_seam_validated:
                        self._pending_phase_seam = prime
                        self._validate_phase_successor_seam(prime)
                        self._pending_phase_seam = None
                        first_seam_validated = True
                    continue
                # The phase lane stops at the last-factor square. Beyond that
                # boundary, keep the exact Legendre rank/search path; no
                # prime-gap bound or unproved period extension is assumed.
                self.discovery_queries += 1
                if self.dag.count(root) == 1:
                    self._commit_covered_root(root)
                    return
                if self.dag.factor_count >= self.max_stages:
                    raise ValueError("prime stage budget exceeded (--max-prime-stages)")
                lo, hi = self.dag.last_factor + 1, root
                while lo < hi:
                    self.dag.charge(lo.bit_length() + hi.bit_length())
                    mid = (lo + hi) // 2
                    self.discovery_queries += 1
                    if self.dag.count(mid) > 1:
                        hi = mid
                    else:
                        lo = mid + 1
                self.dag.append_consecutive_factor(lo)

    def _commit_covered_root(self, root: int) -> None:
        self.covered_root = root
        self._committed_covered_root = root
        self._covered_factor_authority = self.dag.factor_source_identity()
        self._covered_factor_count = self.dag.factor_count
        self._covered_last_factor = self.dag.last_factor
        self._coverage_publishable = True

    def _validate_phase_successor_seam(self, prime: int) -> None:
        parent_depth = self.dag.factor_count - 1
        self.discovery_queries += 2
        if (
            self.dag.count(prime - 1, parent_depth) != 1
            or self.dag.count(prime, parent_depth) != 2
        ):
            raise RuntimeError("prime phase successor lost its rank seam")

    def count_leq(self, value: int) -> int:
        if value < 2:
            return 0
        if self._balanced:
            return self.count_prime_interval(2, value + 1)
        self.cover(value)
        if value <= self.dag.last_factor:
            self.dag.charge(value.bit_length())
            return self.dag.factor_rank(value)
        # All composites <= value have a covered prime factor. Survivors are
        # exactly 1 and primes outside the descriptor; restore the known prefix.
        # Apply the last source-discovered prime as the actual zero-phase
        # partial successor action.  This avoids constructing its full W-period
        # while retaining the exact multiplication-bijection recurrence.
        return self.dag.count_via_fresh_successor(value) + self.dag.factor_count - 1

    def count_prime_interval(self, lower: int, upper: int) -> int:
        """Count primes in ``[lower, upper)`` through the admitted fresh-q image."""
        if (
            type(lower) is not int
            or type(upper) is not int
            or lower < 2
            or lower > upper
        ):
            raise ValueError("invalid production prime interval")
        if lower == upper:
            return 0
        # Native is a bounded unresolved-interval terminal. If the already
        # authenticated source covers a bounded wheel, use its macro first.
        if (
            self._balanced
            and not self._balanced_strict
            and self.covered_root >= isqrt(upper - 1)
            and self.dag.factor_count <= 10
        ):
            self.require_coverage(isqrt(upper - 1))
        elif self._balanced and upper - 1 <= balanced_count.MAX_ENDPOINT:
            if self._balanced_owner is None:
                self._balanced_owner = balanced_count.BalancedCountOwner(
                    self.dag,
                    self.max_stages,
                    hybrid=self._balanced_segmented,
                    terminal_cache=self._balanced_terminal_cache,
                )
            return self._balanced_owner.count(lower, upper)
        elif self._balanced:
            if self._balanced_strict:
                raise ValueError("balanced prime endpoint exceeds native domain")
            if self._balanced_owner is not None:
                self._balanced_owner.close()
            self._balanced = False
        self.cover(upper - 1)
        if self._weighted and self.dag.factor_count >= 4:
            self.require_coverage(isqrt(upper - 1))
            lease = self._lease
            cacheable = (
                self._weighted_interval_cache_enabled
                and lease is not None
                and self.dag.shared_lease is lease
            )
            key = (_WEIGHTED_INTERVAL_KEY, lower, upper)
            if cacheable and lease is not None:
                cached = lease.get_issued(key, _PRIME_CACHE_RECORD_ISSUER, MISSING)
                if cached is not MISSING:
                    if type(cached) is not int or not 0 <= cached <= upper - lower:
                        raise RuntimeError("invalid issued prime interval count")
                    self.dag.charge()
                    self.dag.ledger.bump(_prime_keys.PRIME_WEIGHTED_INTERVAL_HITS)
                    return cached
            prefix = self.dag.factor_rank(upper - 1) - self.dag.factor_rank(lower - 1)
            survivors = self.dag.count_weighted_interval(
                lower - 1,
                upper - 1,
                self.dag.factor_count,
                fused_masks=self._fused_masks,
            )
            result = survivors + prefix
            if not 0 <= result <= upper - lower:
                raise RuntimeError("invalid computed prime interval count")
            if cacheable and lease is not None:
                lease.put_issued(key, result, _PRIME_CACHE_RECORD_ISSUER)
            return result
        from number_compiler.sequences.prime.partial_successor_image import (
            PrimePartialSuccessorQuery,
        )

        query = self.partial_successor_query
        if query is None:
            query = PrimePartialSuccessorQuery(self.dag)
            self._partial_query = query
        return query.count_primes(lower, upper, self.dag.factor_count)

    def carry_hermite_interval(
        self,
        lower: int,
        upper: int,
        residue: int,
        digit: int,
        order: int,
        sigma: int = 1,
        signed: bool = False,
    ) -> int:
        """Use an already authenticated prefix, never a hidden rank acquisition."""
        if self._partial_query is None:
            from number_compiler.sequences.prime.partial_successor_image import (
                PrimePartialSuccessorQuery,
            )

            self._partial_query = PrimePartialSuccessorQuery(self.dag)
        return self._partial_query.carry_hermite_primes(
            lower,
            upper,
            self.dag.factor_count,
            residue,
            digit,
            order,
            sigma,
            signed,
        )

    def balanced_valley(
        self, histogram: tuple[int, ...], lower: int, upper: int, center: int
    ) -> BalancedValleyBand:
        """Issue an explicit physical valley interval under this rank owner.

        ``histogram`` holds counts for digits 1 through F and ``center`` is a
        certified lower bound for the zero separator. The returned context
        manager supplies a nonzero endpoint and first/last prime labels for
        (lower, upper], where 5 <= lower <= upper <= 2*lower. Unsupported
        inlets raise ValueError; the caller must choose an exact fallback.
        This inlet is distinct from the ordinary prime observation recurrence.
        """
        from number_compiler.sequences.prime.balanced_valley import BalancedValleyBand

        return BalancedValleyBand(self.dag, histogram, lower, upper, center)

    def close(self) -> None:
        # The process pin must be released even if a local owner rejects cleanup.
        # Register in reverse ownership order; ExitStack runs every callback.
        with ExitStack() as cleanup:
            if self._lease is not None:
                cleanup.callback(self._lease.close)
            cleanup.callback(self.dag.close)
            if self._balanced_owner is not None:
                cleanup.callback(self._balanced_owner.close)
            if self._partial_query is not None:
                query = self.partial_successor_query
                if query is None:
                    raise RuntimeError("prime query lost its partial successor")
                query.close()
                self._partial_query = None
        self._lease = None

    def require_coverage(self, root: int) -> None:
        """Recheck the committed root and its exact factor-source binding."""
        if (
            not self._coverage_publishable
            or type(self.covered_root) is not int
            or self.covered_root != self._committed_covered_root
            or root > self.covered_root
            or not self.dag.is_current_factor_source(self._covered_factor_authority)
            or self.dag.factor_count != self._covered_factor_count
            or self.dag.last_factor != self._covered_last_factor
        ):
            raise RuntimeError("prime prefix coverage is incomplete")

    def record_balanced_usage(self) -> tuple[int, int | None, int | None]:
        """Publish native retention metrics and report rows, work, and peak rows."""
        native = self._balanced_owner
        if native is None:
            return 0, None, None
        rows = native.rows
        native.record_retention()
        return rows, native.work, native.peak_rows

    def publish(self) -> None:
        """Publish only admitted source metadata; selected endpoints stay local."""
        if self._balanced:
            return
        self.require_coverage(self.covered_root)
        if self._lease is None or self.dag.factor_count > MAX_SHARED_FACTOR_STAGES:
            return
        if self.covered_root < self._cached_covered_root:
            return
        # This is the admitted recurrence footprint, not merely the smaller
        # number of root states retained by the process cache.  A warm request
        # therefore cannot use reuse to evade its state budget.
        state_count = max(self._imported_states, len(self.dag.memo))
        factors = self.dag.primes
        self._lease.put_issued(
            _PREFIX_KEY,
            (self.covered_root, factors, state_count),
            _PRIME_CACHE_RECORD_ISSUER,
        )

    def shared_metrics(
        self,
    ) -> tuple[int, int, int | None, int | None, int, int, int]:
        if self._lease is None or self._cache_start is None:
            # An unleased owner has no occupancy snapshot or cache work.
            return 0, 0, None, None, 0, 0, 0
        # Take the snapshot before releasing the lease and its partition pin.
        return self._lease.stats().metrics_since(self._cache_start)


def _select_by_certified_short_wheel(
    context: PrimePrefixRank,
    odd_start: int,
    index: int,
    length: int,
) -> tuple[int, int, int]:
    """Select the ordered short interval using an admitted factor prefix."""
    remaining = index
    rounds = max_window = probes = divisions = batches = 0
    while True:
        max_window = max(max_window, length)
        high = odd_start + 2 * (length - 1)
        context.cover(high)
        context.require_coverage(isqrt(high))
        dag = context.dag
        identity = dag.factor_source_identity()
        scratch_owner = dag.ledger.register(
            f"prime.short-wheel-{dag.ledger.owner_count}", "prime_short_wheel"
        )
        try:
            with dag.ledger.reservation(
                scratch_owner, entries=dag.factor_count, nodes=dag.factor_count
            ):
                factors = dag.primes
                try:
                    if factors[:4] != ORDERED_WHEEL_210_FACTORS:
                        raise RuntimeError(
                            "short wheel scan requires the certified 210-wheel"
                        )
                    block = (odd_start // 210) * 210
                    slot = bisect_left(ORDERED_WHEEL_210_RESIDUES, odd_start % 210)
                    batches += 1
                    while True:
                        if slot == len(ORDERED_WHEEL_210_RESIDUES):
                            block += 210
                            slot = 0
                        candidate = block + ORDERED_WHEEL_210_RESIDUES[slot]
                        slot += 1
                        if candidate > high:
                            break
                        dag.charge(candidate.bit_length())
                        probes += 1
                        is_prime = True
                        for factor in islice(
                            factors, len(ORDERED_WHEEL_210_FACTORS), None
                        ):
                            if factor * factor > candidate:
                                break
                            dag.charge(candidate.bit_length() + factor.bit_length())
                            divisions += 1
                            if candidate % factor == 0:
                                is_prime = False
                                break
                        if is_prime:
                            if remaining == 0:
                                if not dag.is_current_factor_source(identity):
                                    raise RuntimeError(
                                        "short wheel lost its factor-source seam"
                                    )
                                dag.ledger.bump(
                                    _prime_keys.PRIME_SUCCESSOR_SHORT_WHEEL_PROBES,
                                    probes,
                                )
                                dag.ledger.bump(
                                    _prime_keys.PRIME_SUCCESSOR_SHORT_WHEEL_DIVISIONS,
                                    divisions,
                                )
                                dag.ledger.bump(
                                    _prime_keys.PRIME_SUCCESSOR_SHORT_WHEEL_BATCHES,
                                    batches,
                                )
                                return candidate, rounds, max_window
                            remaining -= 1
                finally:
                    del factors
        finally:
            dag.ledger.mark_disposed(scratch_owner)
        if not dag.is_current_factor_source(identity):
            raise RuntimeError("short wheel lost its factor-source seam")
        odd_start = high + 2
        length *= 2
        rounds += 1


def guarded_rank_offset(
    low: int,
    high: int,
    low_rank: int,
    high_rank: int,
    target: int,
    physical_left: int,
    round_index: int,
) -> tuple[int, RankPivotReason]:
    """Choose a bounded proposal; only an exact count can update the bracket."""
    width = high - low
    if width <= 1 or not (low_rank <= target < high_rank):
        raise ValueError("prime pivot requires a nontrivial certified rank bracket")
    midpoint = low + width // 2
    if width <= 4:
        return midpoint, RankPivotReason.SMALL_MIDPOINT
    if round_index % 5 == 4:
        return midpoint, RankPivotReason.FORCED_MIDPOINT
    if round_index == 0:
        distance = target - low_rank + 1
        if distance.bit_length() > 50:
            return midpoint, RankPivotReason.LARGE_MIDPOINT
        offset = low + int(distance * log(physical_left + 2) / 2)
        reason = RankPivotReason.DENSITY
    else:
        offset = low + (target - low_rank + 1) * width // (high_rank - low_rank)
        reason = RankPivotReason.INTERPOLATION
    guard = max(1, width // 8)
    return min(high - guard, max(low + guard, offset)), reason


def _nth_prime_at_or_after(
    start: int,
    index: int,
    *,
    leaf_length: int = 8,
    max_states: int = 131_072,
    max_work: int = 1_000_000,
    max_stages: int = 4096,
    shared_cache: bool = False,
    _weighted: bool = False,
    _fused_masks: bool = False,
    _balanced: bool = False,
    _balanced_segmented: bool = True,
    _balanced_strict: bool = False,
    _balanced_terminal_cache: tuple[int, int] = (0, 0),
    _pivot: RankPivotMode = RankPivotMode.BISECTION,
) -> tuple[int, PrimeRankSelectMetrics]:
    """Return zero-based prime index at/above start, with finite work budgets.

    ``leaf_length`` remains the initial window-size hint for Python compatibility;
    rank descent now reaches a singleton without materializing a leaf bitmap.
    """
    start = require_integer(start, "prime start", 0)
    index = require_integer(index, "prime index", 0)
    leaf_length = require_integer(leaf_length, "prime initial window", 8)
    if start < 0 or index < 0 or leaf_length < 8:
        raise ValueError((start, index, leaf_length))
    if any(type(v) is not int or v < 1 for v in (max_states, max_work, max_stages)):
        raise ValueError(
            "prime states, work and stage budgets must be positive integers"
        )
    if type(shared_cache) is not bool:
        raise TypeError("prime shared-cache flag must be a boolean")
    if type(_pivot) is not RankPivotMode:
        raise TypeError("prime rank pivot mode must be a RankPivotMode")
    if _pivot is RankPivotMode.GUARDED and not (_weighted or _balanced):
        raise ValueError("guarded rank pivot requires weighted interval admission")
    remaining = index
    if start <= 2:
        if remaining == 0:
            return 2, PrimeRankSelectMetrics(0, 0, 0, 0, 0, 0)
        remaining -= 1
        odd_start = 3
    else:
        odd_start = start if start & 1 else start + 1
    # This is only a starting window, never an assumed prime-density bound.
    # Exact doubling handles sparse windows; smaller admission avoids discovering
    # unnecessary factor stages for the former 16*n odd-candidate overestimate.
    length = max(leaf_length, 4 * (remaining + 1))
    compilations = expansions = descents = max_length = 0
    count = 0
    pivot_counts: dict[RankPivotReason, int] = {}
    context = PrimePrefixRank(
        max_states=max_states,
        max_work=max_work,
        max_stages=max_stages,
        shared_cache=shared_cache,
        _weighted=_weighted,
        _fused_masks=_fused_masks,
        _balanced=_balanced,
        _balanced_segmented=_balanced_segmented,
        _balanced_strict=_balanced_strict,
        _balanced_terminal_cache=_balanced_terminal_cache,
    )

    def compile_count(block_start: int, block_length: int) -> int:
        nonlocal compilations, max_length
        compilations += 1
        max_length = max(max_length, block_length)
        high = block_start + 2 * (block_length - 1)
        return context.count_prime_interval(block_start, high + 1)

    short_scan = (
        not _balanced
        and start >= _SHORT_SCAN_MIN_START
        and index <= _SHORT_SCAN_MAX_RELATIVE_INDEX
        and length <= _SHORT_SCAN_MAX_INITIAL_ODD_WINDOW
    )
    with closing(context):
        if short_scan:
            odd_start, expansions, max_length = _select_by_certified_short_wheel(
                context, odd_start, remaining, length
            )
            remaining = 0
            length = 1
        else:
            while True:
                count = compile_count(odd_start, length)
                if count > remaining:
                    break
                remaining -= count
                odd_start += 2 * length
                length *= 2
                expansions += 1
        if _pivot is RankPivotMode.GUARDED and not short_scan and 2 * length >= 2048:
            left, right = 0, length
            left_rank, right_rank = 0, count
            target, block_start = remaining, odd_start
            while right - left > 1:
                pivot, reason = guarded_rank_offset(
                    left,
                    right,
                    left_rank,
                    right_rank,
                    target,
                    block_start + 2 * left,
                    descents,
                )
                pivot_counts[reason] = pivot_counts.get(reason, 0) + 1
                if not left < pivot < right:
                    raise RuntimeError("prime pivot left its certified bracket")
                mid_rank = left_rank + compile_count(
                    block_start + 2 * left, pivot - left
                )
                if target < mid_rank:
                    right, right_rank = pivot, mid_rank
                else:
                    left, left_rank = pivot, mid_rank
                descents += 1
            if right_rank - left_rank != 1 or target != left_rank:
                raise RuntimeError("prime pivot did not isolate a prime")
            odd_start = block_start + 2 * left
            remaining = 0
        else:
            if _pivot is RankPivotMode.GUARDED and not short_scan:
                pivot_counts[RankPivotReason.INITIAL_SMALL] = 1
            while length > 1:
                left_length = length // 2
                left_count = compile_count(odd_start, left_length)
                if remaining < left_count:
                    length = left_length
                else:
                    remaining -= left_count
                    odd_start += 2 * left_length
                    length -= left_length
                descents += 1
        dag = context.dag
        for reason, count in pivot_counts.items():
            dag.ledger.bump(reason.value, count)
        partial = context.partial_successor_query
        if partial is None and not short_scan and not (_weighted or _balanced):
            raise RuntimeError("prime selection did not publish its partial successor")
        scheduler_work = (
            dag.ledger.counters.get(_prime_keys.PRIME_SUCCESSOR_SCHEDULER_WORK, 0)
            if partial is not None
            else None
        )
        scheduler_allocations = (
            partial.peak_scheduler_entries if partial is not None else None
        )
        native_rows, native_work, native_peak_rows = context.record_balanced_usage()
        context.publish()
        (
            shared_hits,
            shared_misses,
            shared_entries,
            shared_bytes,
            shared_evictions,
            shared_bypasses,
            shared_publications,
        ) = context.shared_metrics()
        return odd_start, PrimeRankSelectMetrics(
            compilations,
            dag.work,
            max_length,
            1,
            expansions,
            descents,
            len(dag.memo),
            dag.cache_hits,
            dag.factor_count,
            context.discovery_queries,
            dag.peak_pending_frames,
            len(dag.memo) + len(dag.progression_memo) + dag.factor_count + native_rows,
            dag.arithmetic_bit_work,
            0,
            shared_hits,
            shared_misses,
            shared_entries,
            shared_bytes,
            shared_evictions,
            shared_bypasses,
            shared_publications,
            context.admission_work,
            scheduler_work,
            scheduler_allocations,
            tuple(
                sorted(
                    (name, count)
                    for name, count in dag.ledger.counters.items()
                    if name
                    not in (
                        _prime_keys.PRIME_BALANCED_NATIVE_WORK,
                        _prime_keys.PRIME_BALANCED_PEAK_ROWS,
                    )
                    and name.startswith(
                        (
                            "source_image_",
                            "prime_partial_successor_",
                            "prime_successor_",
                            "prime_spatial_",
                            "prime_balanced_",
                            "prime_weighted_",
                            "prime_pivot_",
                        )
                    )
                )
            ),
            innovation_collapses=dag.ledger.counters.get(
                _prime_keys.PRIME_BIRTH_INNOVATION_COLLAPSES, 0
            ),
            innovation_stages=dag.ledger.counters.get(
                _prime_keys.PRIME_BIRTH_INNOVATION_STAGES, 0
            ),
            native_work=native_work,
            native_peak_rows=native_peak_rows,
        )


def nth_prime_at_or_after(
    start: int,
    index: int,
    *,
    leaf_length: int = 8,
    max_states: int = 131_072,
    max_work: int = 1_000_000,
    max_stages: int = 4096,
    shared_cache: bool = False,
    count_mode: Literal["auto", "balanced", "hybrid", "legacy"] = "auto",
) -> tuple[int, PrimeRankSelectMetrics]:
    """Return the selected prime and its query-owned work measurements."""
    standard_request = (
        type(start) is int
        and type(index) is int
        and 0 <= start < 2**24
        and leaf_length == 8
        and max_states == 131_072
        and max_work == 1_000_000
        and max_stages == 4096
    )
    weighted = standard_request and 200 <= index <= 4096
    if type(count_mode) is not str or count_mode not in (
        "auto",
        "balanced",
        "hybrid",
        "legacy",
    ):
        raise ValueError("invalid prime count mode")
    explicit = count_mode in ("balanced", "hybrid")
    auto_native = (
        count_mode == "auto" and standard_request and 4097 <= index <= 1_000_000
    )
    native = (
        explicit or (auto_native and balanced_count.default_on_host())
    ) and balanced_count.available()
    if explicit and not native:
        raise ValueError(
            "balanced prime kernel not installed; build the optional extension"
        )
    fused = weighted and 2**17 <= start < 2**21
    pivot = (
        RankPivotMode.GUARDED
        if native or (weighted and start < 2**21)
        else RankPivotMode.BISECTION
    )
    return _nth_prime_at_or_after(
        start,
        index,
        leaf_length=leaf_length,
        max_states=max_states,
        max_work=max_work,
        max_stages=max_stages,
        shared_cache=shared_cache,
        _weighted=weighted,
        _fused_masks=fused,
        _balanced=native,
        _balanced_segmented=(count_mode == "hybrid"),
        _balanced_strict=explicit,
        _balanced_terminal_cache=(2, 16384)
        if native and max_states >= 32768 and (start >= 1_000_000 or index >= 100_000)
        else (0, 0),
        _pivot=pivot,
    )


__all__ = ["PrimeRankSelectMetrics", "nth_prime_at_or_after"]

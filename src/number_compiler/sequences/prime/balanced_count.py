"""Request-owned native arithmetic profile and exact budgeted prime counts.

The balanced kernel proves counts directly by the wheel-unit Dirichlet log;
its authority is independent of the growing consecutive-factor descriptor.
The optional narrow sieve is a different, explicitly metered terminal.
"""

from __future__ import annotations

from importlib import import_module
from platform import machine
from sys import platform
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.resources.metric_keys import prime as _prime_keys
from number_compiler.resources.owned_memo import LedgerReservation

if TYPE_CHECKING:
    from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG

MAX_ENDPOINT = 10**12
_MAX_ROWS = 1_000_000
_ROW_CELLS = 16
_MAX_U64 = (1 << 64) - 1


class _Kernel(Protocol):
    def hex_window(
        self, factors: tuple[int, ...], histogram: tuple[int, ...], allowance: int
    ) -> tuple[tuple[int, ...] | None, int, int]: ...

    def hex_histogram(
        self, factor: int, histogram: tuple[int, ...]
    ) -> tuple[int, ...]: ...

    def create(self, mode: int = 0, capacity: int = 0) -> object: ...

    def count(
        self,
        session: object,
        lower: int,
        upper: int,
        work: int,
        states: int,
        stages: int,
        hybrid: bool,
    ) -> tuple[int, ...]: ...


def _load() -> _Kernel | None:
    try:
        return cast(_Kernel, import_module("number_compiler.kernels._prime_count"))
    except ModuleNotFoundError as error:
        if error.name != "number_compiler.kernels._prime_count":
            raise
        return None


def load_kernel() -> _Kernel | None:
    """Load the optional kernel for related prime consumers."""
    return _load()


def available() -> bool:
    """A normal package build may install the optional C++ extension."""
    return _load() is not None


def default_on_host() -> bool:
    """Limit automatic selection to the host class measured with the CLI."""
    return platform == "linux" and machine().lower() in {"x86_64", "amd64"}


_COUNTERS = (
    "profile_builds",
    "profile_hits",
    "profile_products",
    "range_visits",
    "degree_contractions",
    "expanded_rows",
    "inserted_rows",
    "canceled_rows",
    "degree_two_terminals",
    "degree_three_terminals",
    "candidate_slots",
    "basis_slots",
    "basis_primes",
    "sieve_marks",
    "pair_probes",
    "triple_probes",
    "pair_cache_hits",
    "triple_cache_hits",
    "pair_cache_misses",
    "triple_cache_misses",
    "terminal_cache_writes",
    "terminal_cache_replacements",
    "shared_pair_probes",
    "residual_probes",
    "partial_triple_hits",
    "terminal_cache_discards",
)


class BalancedCountOwner:
    """One profile and optional terminal table per request; no process-wide cache.

    The ledger delegates a finite live-row reservation before entering native
    code. The kernel refuses work/allocations before executing them. It returns
    spent work even on budget refusal; the surviving profile and optional terminal table keep their
    reservation. Native rows (not scalar coefficient cells) are the state unit;
    each row is charged sixteen logical cells in the node ledger.
    """

    def __init__(
        self,
        dag: CoprimeRankDAG,
        max_stages: int,
        *,
        hybrid: bool,
        terminal_cache: tuple[int, int] = (0, 0),
    ) -> None:
        kernel = _load()
        if kernel is None:
            raise ValueError(
                "balanced prime kernel not installed; build the optional extension"
            )
        dag.charge()  # constant native session admission
        self._dag = dag
        self._kernel = kernel
        self._session: object | None = kernel.create(*terminal_cache)
        self._owner = dag.ledger.register(
            "prime.balanced", "native arithmetic profile and scratch"
        )
        self._reservation = LedgerReservation(dag.ledger, self._owner)
        self._max_stages = max_stages
        self._hybrid = hybrid
        self.rows = self.cache_rows = self.peak_rows = self.peak_basis_primes = 0
        self.work = 0
        self.fixed_stages = 0
        self._held = 0

    def count(self, lower: int, upper: int) -> int:
        """Exact [lower,upper) prime count, publishing only a successful reply."""
        if self._session is None:
            raise RuntimeError("balanced prime owner is closed")
        if (
            type(lower) is not int
            or type(upper) is not int
            or not 2 <= lower <= upper <= MAX_ENDPOINT + 1
        ):
            raise ValueError("invalid balanced prime interval")
        if lower == upper:
            return 0
        dag = self._dag
        dag.charge_many(0)  # validate the live query owner before delegation
        other = dag.ledger.entries - dag.factor_count - self._held
        limit = (
            _MAX_ROWS
            if dag.max_states is None
            else min(_MAX_ROWS, dag.max_states - other)
        )
        if limit < self._held or limit < 1:
            raise ValueError("prime state budget exceeded (--max-prime-states)")
        work = (
            _MAX_U64 if dag.max_work is None else min(_MAX_U64, dag.max_work - dag.work)
        )
        if work < 0:
            raise ValueError("prime work budget exceeded (--max-prime-work)")
        # Delegate the available envelope before native allocations. This is a
        # reservation, not a claim that all of it was actually allocated.
        extra = limit - self._held
        self._reservation.reserve(entries=extra, nodes=extra * _ROW_CELLS)
        self._held = limit
        try:
            reply = self._kernel.count(
                self._session,
                lower - 1,
                upper - 1,
                work,
                limit,
                min(self._max_stages, _MAX_U64),
                self._hybrid,
            )
            status, result, spent, rows, peak, *stats, cache_rows, segmented = reply
            if (
                len(stats) != len(_COUNTERS)
                or not 0 <= rows <= peak <= limit
                or not 0 <= cache_rows <= rows
                or not 0 <= spent <= work
                or status not in range(5)
                or segmented not in (0, 1)
                or any(x < 0 for x in stats)
            ):
                raise RuntimeError("invalid balanced prime kernel accounting")
            # Charge even a refused query, before looking at its answer.
            dag.charge_many(spent, 64 * spent)
            self.work += spent
            self._reservation.release(
                entries=limit - rows, nodes=(limit - rows) * _ROW_CELLS
            )
            self._held = self.rows = rows
            self.cache_rows = cache_rows
            self.peak_rows = max(self.peak_rows, peak)
            self.peak_basis_primes = max(
                self.peak_basis_primes, stats[_COUNTERS.index("basis_primes")]
            )
            for name, amount in zip(_COUNTERS, stats, strict=True):
                if amount:
                    dag.ledger.bump("prime_balanced_" + name, amount)
            dag.ledger.bump(_prime_keys.PRIME_BALANCED_NATIVE_WORK, spent)
            dag.ledger.bump(
                "prime_balanced_"
                + ("segmented_queries" if segmented else "log_queries")
            )
            if status:
                dag.ledger.bump(_prime_keys.PRIME_BALANCED_REFUSALS)
                messages = {
                    1: "prime work budget exceeded (--max-prime-work)",
                    2: "prime state budget exceeded (--max-prime-states)",
                    3: "prime stage budget exceeded (--max-prime-stages)",
                }
                if status in messages:
                    raise ValueError(messages[status])
                raise RuntimeError("balanced prime arithmetic invariant failed")
            if not segmented and not self.fixed_stages:
                self.fixed_stages = 4
                dag.ledger.bump(_prime_keys.PRIME_BALANCED_FIXED_WHEEL_FACTORS, 4)
            if not 0 <= result <= upper - lower:
                raise RuntimeError("invalid computed balanced prime interval count")
            return result
        except BaseException:
            # Never retain a failed native transaction or its reservation.
            self.close()
            raise

    def record_retention(self) -> None:
        """Publish request-end native occupancy and basis high water."""
        ledger = self._dag.ledger
        ledger.bump(
            _prime_keys.PRIME_BALANCED_RETAINED_PROFILE_ROWS,
            self.rows - self.cache_rows,
        )
        ledger.bump(_prime_keys.PRIME_BALANCED_RETAINED_TERMINAL_ROWS, self.cache_rows)
        ledger.bump(
            _prime_keys.PRIME_BALANCED_PEAK_BASIS_PRIMES, self.peak_basis_primes
        )

    def close(self) -> None:
        if self._session is None:
            return
        self._session = None  # drops all native storage before the ledger debit
        self._reservation.close()
        self._held = self.rows = self.cache_rows = 0
        self._dag.ledger.mark_disposed(self._owner)

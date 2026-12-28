"""Bounded source-issued decimal band from the last ordered ×5 H ports."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from itertools import count as serials

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.carry.padded_h_indexed_decimal import (
    issued_five_decimal_band,
)
from number_compiler.arithmetic.carry.padded_h_port_events import (
    PaddedHFinalPortDemand,
    PaddedHPortEvent,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_execute_slp
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger

_SERIAL = serials()


@dataclass(frozen=True, slots=True)
class IssuedFiveBand:
    """Digits and actual grammar visits for one issued physical query."""

    digits: tuple[int, ...]
    work: int
    fallback: bool = False
    fallback_work: int = 0
    streamed: bool = False
    visited: int = 0


def _validate_band_request(
    start: int,
    count: int,
    max_state_bits: int,
    max_projection_work: int | None,
    fallback: bool,
) -> None:
    if any(type(value) is not int for value in (start, count)) or (
        max_projection_work is not None and type(max_projection_work) is not int
    ):
        raise TypeError("ordered H band coordinates and work must be integers")
    if type(fallback) is not bool:
        raise TypeError("ordered H fallback selector must be Boolean")
    if (
        start < 0
        or count < 1
        or (max_projection_work is not None and max_projection_work < 0)
    ):
        raise ValueError("ordered H band needs nonnegative coordinates and work")
    if max_projection_work is not None and max_projection_work < count:
        raise BlockContextBudgetExceeded("ordered H band exceeds its work budget")
    if type(max_state_bits) is not int or max_state_bits < 1:
        raise ValueError("ordered H band needs a positive state-bit budget")
    if count > max_state_bits:
        raise BlockContextBudgetExceeded("ordered H band exceeds its state-bit budget")


def _project_five_root(
    cells: LedgerSLPArena,
    root: int,
    start: int,
    count: int,
    ledger: ResourceLedger,
    scratch_owner: int,
    limit: int | None,
    work_meter: HWorkMeter | None = None,
    on_digit: Callable[[int], bool] | None = None,
) -> tuple[tuple[int, ...], int]:
    """Charge and read a bounded physical band from this exact H root."""
    if limit is None:
        limit = (2 * count + 2) * len(cells.nodes) + count
    return issued_five_decimal_band(
        cells,
        root,
        start,
        count,
        ledger=ledger,
        scratch_owner=scratch_owner,
        max_work=limit,
        on_work=work_meter.charge if work_meter is not None else None,
        on_digit=on_digit,
    )


def issued_five_h_band(
    seed: int,
    generation: int,
    start: int,
    count: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_state_bits: int,
    max_projection_work: int | None,
    fallback: bool = False,
) -> IssuedFiveBand:
    """Read units-first digits from the exact final H inlet, without an endpoint.

    A refusal (including an unaligned physical predecessor) grants no readout.
    The work bound counts grammar scheduling, summary construction, output
    digits and every node visited by an indexed port read; H execution retains
    its own charges. With no explicit cap, the live SLP node count and
    requested width supply a finite conservative bound. An enabled fallback
    reads from the same computed H root and reports its work separately.
    """
    _validate_band_request(start, count, max_state_bits, max_projection_work, fallback)
    output = LedgerSLPArena(ledger, f"five-h-band-{next(_SERIAL)}", "h_port_band")
    demand = PaddedHFinalPortDemand(output)
    issued: IssuedFiveBand | None = None
    work = 0
    limit = max_projection_work

    def charge() -> None:
        nonlocal work
        if limit is None or work >= limit:
            raise BlockContextBudgetExceeded("ordered H band exceeds its work budget")
        work += 1

    def receive(
        query: tuple[int, int, int, int], arena: LedgerSLPArena, root: int
    ) -> None:
        nonlocal issued, limit
        if query != (seed, generation, 5, max_state_bits) or arena is not output:
            raise ValueError("ordered H band source query changed")
        if root != demand.root:
            raise ValueError("ordered H band source root changed")
        if limit is None:
            # A DAG has at most two child edges per node; each indexed read
            # visits at most every node. Include both trim and output work.
            limit = (count + 4) * len(arena.nodes) + count + 1

        # Each event yields one raw H digit. Summaries retain only length and
        # zero edges; no physical row or decimal endpoint is materialized.
        def digit(token: int) -> int:
            event = PaddedHPortEvent.from_token(token)
            return event.c2 + 5 * event.r2

        def join(
            left: tuple[int, int, int], right: tuple[int, int, int]
        ) -> tuple[int, int, int]:
            length = left[0] + right[0]
            prefix = left[1] + right[1] if left[1] == left[0] else left[1]
            suffix = right[2] + left[2] if right[2] == right[0] else right[2]
            return length, prefix, suffix

        def repeat(row: tuple[int, int, int], copies: int) -> tuple[int, int, int]:
            if copies == 0:
                return 0, 0, 0
            if row[1] == row[0]:
                length = row[0] * copies
                return length, length, length
            return row[0] * copies, row[1], row[2]

        with LedgerReservation(ledger, scratch_owner) as reserve:
            reserve.reserve(entries=count, nodes=count)

            def schedule(_node: int) -> None:
                charge()
                reserve.reserve(entries=1, nodes=1)

            def unschedule(_node: int) -> None:
                reserve.release(entries=1, nodes=1)

            def evaluate(_node: int) -> None:
                charge()
                reserve.reserve(entries=1, nodes=1)

            summaries = fold_slp_dag(
                arena,
                root,
                empty_value=(0, 0, 0),
                terminal_value=lambda token: (
                    (1, 1, 1) if digit(token) == 0 else (1, 0, 0)
                ),
                concatenate=join,
                repeat=repeat,
                on_schedule=schedule,
                on_unschedule=unschedule,
                on_evaluate=evaluate,
            )
            length, low_trim, high_trim = summaries[root]
            summaries.clear()
            width = 0 if low_trim == length else length - low_trim - high_trim

            def source_digit(index: int) -> int:
                if not 0 <= index < width:
                    return 0
                return digit(symbol_at(arena, root, low_trim + index, on_visit=charge))

            previous = source_digit(start - 1)
            result: list[int] = []
            for position in range(start, start + count):
                charge()
                current = source_digit(position)
                result.append((5 * current + previous // 2) % 10)
                previous = current
            issued = IssuedFiveBand(tuple(result), work)

    def fallback_emit(cells: LedgerSLPArena, root: int, even: bool) -> int:
        nonlocal issued
        if not fallback:
            return 0
        if even:
            raise ValueError("indexed five-H fallback received a foreign orientation")
        result, fallback_work = _project_five_root(
            cells, root, start, count, ledger, scratch_owner, None
        )
        issued = IssuedFiveBand(result, work, True, fallback_work)
        return 0

    try:
        padded_h_execute_slp(
            seed,
            generation,
            5,
            ledger=ledger,
            scratch_owner=scratch_owner,
            max_state_bits=max_state_bits,
            emit=fallback_emit,
            port_demand=demand,
            on_issued_ports=receive,
            _port_fallback=fallback,
        )
        if issued is None:
            raise ArithmeticError("ordered H band issuer omitted its response")
        return issued
    finally:
        output.dispose()


def issued_five_direct_band(
    seed: int,
    generation: int,
    start: int,
    count: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_state_bits: int,
    max_projection_work: int | None,
    work_meter: HWorkMeter | None = None,
    on_digit: Callable[[int], bool] | None = None,
) -> IssuedFiveBand:
    """Read physical digits from the producer's own normalized H root.

    No predecessor or ordered-port response is acquired. The physical
    ×5 output and both carry seams are checked by the shared indexed owner.
    A visitor may stop after a checked digit; streamed results contain no echo.
    """
    _validate_band_request(start, count, max_state_bits, max_projection_work, False)
    if on_digit is not None and not callable(on_digit):
        raise TypeError("ordered H band visitor must be callable")
    issued: IssuedFiveBand | None = None
    visited = 0

    def visit(digit: int) -> bool:
        nonlocal visited
        if on_digit is None:
            raise ValueError("ordered H stream visitor is unavailable")
        visited += 1
        return on_digit(digit)

    def emit(cells: LedgerSLPArena, root: int, even: bool) -> int:
        nonlocal issued
        if even:
            raise ValueError("indexed five-H read received a foreign orientation")
        result, work = _project_five_root(
            cells,
            root,
            start,
            count,
            ledger,
            scratch_owner,
            max_projection_work,
            work_meter,
            visit if on_digit is not None else None,
        )
        issued = IssuedFiveBand(
            result, work, streamed=on_digit is not None, visited=visited
        )
        return 0

    padded_h_execute_slp(
        seed,
        generation,
        5,
        ledger=ledger,
        scratch_owner=scratch_owner,
        max_state_bits=max_state_bits,
        emit=emit,
        work_meter=work_meter,
    )
    if issued is None:
        raise ArithmeticError("indexed five-H issuer omitted its response")
    return issued

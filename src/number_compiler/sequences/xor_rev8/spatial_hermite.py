"""Ordered Hermite projection of an issued, physically normalized octal SLP."""

from __future__ import annotations

from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.polynomials.primary_jet import PrimaryJetBlock
from number_compiler.resources.owned_memo import LedgerReservation
from number_compiler.sequences.xor_rev8.spatial_rows import SpatialOctalWord

_DEGREE = 2
_MODULUS = 16
_NODES = "xor_rev8_spatial_hermite_summary_nodes"
_INTERVALS = "xor_rev8_spatial_hermite_interval_nodes"
_REPEATS = "xor_rev8_spatial_hermite_powered_repeats"
_HITS = "xor_rev8_spatial_hermite_summary_hits"


def spatial_hermite(word: SpatialOctalWord, start: int, count: int) -> tuple[int, int]:
    """Read D(-1), D'(-1) mod 16 from the exact units-first physical band."""
    _ = word.bit_length
    if type(start) is not int or start < 0 or type(count) is not int or count < 1:
        raise ValueError("Hermite demand needs a nonnegative start and positive count")
    arena = word.arena
    ledger = arena.ledger
    end = min(arena.nodes[word.root].length, start + count)
    begin = min(start, end)
    summaries: dict[int, PrimaryJetBlock] = {}
    identity = PrimaryJetBlock.identity(_DEGREE, _MODULUS)
    visits = 0
    nodes = 0
    repeats = 0
    hits = 0
    with LedgerReservation(ledger, word.scratch) as work:
        # The quotient has bounded coefficient payloads; each retained
        # summary, interval task and intermediate composition is charged.
        work.reserve(nodes=24)

        def reserve_task(amount: int) -> None:
            work.reserve(nodes=amount)

        def release_task(amount: int) -> None:
            work.release(nodes=amount)

        def reserve_summary(_node: int) -> None:
            nonlocal nodes
            work.reserve(nodes=8)
            nodes += 1

        def power(block: PrimaryJetBlock, times: int) -> PrimaryJetBlock:
            nonlocal repeats
            if times == 1:
                return block
            repeats += 1
            return block.power_block(times)

        def full_value(root: int, reverse: bool) -> PrimaryJetBlock:
            nonlocal hits
            if reverse:
                raise ValueError("octal Hermite output uses units-first order")
            found = summaries.get(root)
            if found is not None:
                hits += 1
                return found
            fresh = fold_slp_dag(
                arena,
                root,
                empty_value=identity,
                terminal_value=lambda digit: PrimaryJetBlock.digit(
                    digit, degree=_DEGREE, modulus=_MODULUS
                ),
                concatenate=PrimaryJetBlock.then,
                repeat=power,
                on_schedule=reserve_task,
                on_unschedule=release_task,
                on_evaluate=reserve_summary,
            )
            summaries.update(fresh)
            return fresh[root]

        def visited() -> None:
            nonlocal visits
            visits += 1

        result = fold_slp_interval(
            arena,
            word.root,
            begin,
            end,
            identity=identity,
            length=lambda node: arena.nodes[node].length,
            full_value=full_value,
            compose=PrimaryJetBlock.then,
            repeat=power,
            on_visit=visited,
            on_schedule=reserve_task,
            on_unschedule=release_task,
        )
        if end - begin < count:
            zeros = PrimaryJetBlock.digit(0, degree=_DEGREE, modulus=_MODULUS)
            result = result.then(power(zeros, count - (end - begin)))
        _ = word.bit_length
        if result.length != count:
            raise ValueError("Hermite projection lost its physical band extent")
        ledger.bump(_NODES, nodes)
        ledger.bump(_INTERVALS, visits)
        ledger.bump(_REPEATS, repeats)
        ledger.bump(_HITS, hits)
        return result.jet[0], result.jet[1]

"""Source-conditioned marker cutover, not a temporal-repeat certificate."""

from __future__ import annotations

import random
from collections.abc import Callable
from itertools import product
from typing import cast

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.execution import q19_source_step
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)
from number_compiler.sequences.reverse_add.execution.q19_source_step import (
    source_step_root,
)
from tests.support.private_attributes import private_test_attribute


def _literal(half: tuple[int, ...], center: int | None) -> tuple[tuple[int, ...], bool]:
    raw = half + (() if center is None else (2 * center,)) + half[::-1]
    carry = 0
    digits: list[int] = []
    for s in raw:
        carry, digit = divmod(s + carry, 10)
        digits.append(digit)
    birth = bool(carry)
    if birth:
        digits.append(carry)
    folded = tuple(digits[i] + digits[-1 - i] for i in range((len(digits) + 1) // 2))
    return (19 + len(digits) % 2, *folded, 21), birth


def test_source_ports_align_with_decimal_carries_and_physical_hinge() -> None:
    apply_carry = cast(
        Callable[[int, int], int], private_test_attribute(q19_source_step, "_carry")
    )
    # Exhaust every Q19 atom and both carry ports, then both directions of
    # every two-atom word. These are the executable cases of the port lemmas.
    for s, carry in product(range(19), range(2)):
        assert apply_carry(s, carry) == (s + carry) // 10
    for a, b, inlet in product(range(19), range(19), range(2)):
        for word in ((a, b), (b, a)):
            response = inlet
            for symbol in word:
                response = apply_carry(symbol, response)
            repeated = response
            for symbol in word:
                repeated = apply_carry(symbol, repeated)
            assert repeated == response

    ledger = ResourceLedger()
    owner = ledger.register("q19-port-boundary-check", "scratch")
    arena = LedgerSLPArena(ledger, "q19-port-boundary", "test")
    try:
        for s in range(19):
            for center in (None, *range(10)):
                expected, birth = _literal((s,), center)
                parts = [arena.terminal(19 + (center is not None)), arena.terminal(s)]
                if center is not None:
                    parts.append(arena.terminal(2 * center))
                parts.append(arena.terminal(21))
                root = arena.concat_many(parts)
                width = 2 + int(center is not None)
                actual = source_step_root(arena, root, width, birth, owner)
                assert (
                    tuple(symbol_at(arena, actual, i) for i in range(len(expected)))
                    == expected
                )
                with pytest.raises(ValueError, match="growth guard"):
                    source_step_root(arena, root, width, not birth, owner)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_repeated_source_four_port_action_against_physical_oracle() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("q19-source-step-check", "scratch")
    arena = LedgerSLPArena(ledger, "q19-source-step", "test")
    rng = random.Random(196)
    try:
        for n in (1, 2, 3, 4, 8, 16):
            for _ in range(100):
                motif = tuple(rng.randrange(19) for _ in range(n))
                count = rng.randrange(1, 10)
                center = rng.randrange(10) if rng.randrange(2) else None
                half = motif * count
                expected, birth = _literal(half, center)
                parts = [
                    arena.terminal(19 + int(center is not None)),
                    arena.repeat(arena.word(motif), count),
                ]
                if center is not None:
                    parts.append(arena.terminal(2 * center))
                parts.append(arena.terminal(21))
                root = arena.concat_many(parts)
                width = 2 * len(half) + int(center is not None)
                actual = source_step_root(arena, root, width, birth, owner)
                assert arena.nodes[actual].length == len(expected)
                assert (
                    tuple(symbol_at(arena, actual, i) for i in range(len(expected)))
                    == expected
                )
                assert ledger.account_usage(owner) == (0, 0)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.entries == ledger.nodes == 0


def test_astronomical_repeat_uses_constant_number_of_action_rows() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("q19-astronomical-check", "scratch")
    arena = LedgerSLPArena(ledger, "q19-astronomical", "test")
    try:
        count = 10**100
        root = arena.concat_many(
            (
                arena.terminal(19),
                arena.repeat(arena.word((15, 6)), count),
                arena.terminal(21),
            )
        )
        before = len(arena.nodes)
        actual = source_step_root(arena, root, 4 * count, True, owner)
        # First marker 6, all 2N-1 internal adjacent sums 12, center 6.
        assert arena.nodes[actual].length == 2 * count + 3
        for i, expected in (
            (0, 20),
            (1, 6),
            (2, 12),
            (count, 12),
            (2 * count, 12),
            (2 * count + 1, 12),
            (2 * count + 2, 21),
        ):
            assert symbol_at(arena, actual, i) == expected
        assert ledger.counters["reverse_q19_source_step_nodes"] == 4
        assert len(arena.nodes) - before < 32
        assert ledger.account_usage(owner) == (0, 0)
        with pytest.raises(ValueError, match="growth guard"):
            source_step_root(arena, root, 4 * count, False, owner)
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("digits", ((6, 9) * 1024, (1,) * 2048, (9, 1, 4) * 683))
def test_issued_owner_continuation_never_recovers_packed_word(
    monkeypatch: pytest.MonkeyPatch, digits: tuple[int, ...]
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_SOURCE_STEP", "1")
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        a = owner.publish_broadword_source(1)
        n = len(digits) // 2
        expected, _ = _literal(
            tuple(digits[i] + digits[-1 - i] for i in range(n)),
            digits[n] if len(digits) % 2 else None,
        )

        def forbidden(*_args: object, **_kwargs: object) -> object:
            raise AssertionError("expanded an admitted repeated source")

        monkeypatch.setattr(
            ReversePairQ19OutputOwner, "_resume_owned_broadword_frame", forbidden
        )
        b = owner.publish_broadword_source(2)
        assert (
            tuple(symbol_at(owner.arena, b.root, i) for i in range(len(expected)))
            == expected
        )
        assert ledger.counters["reverse_q19_source_step_publications"] == 1
        assert ledger.counters["reverse_q19_broadword_semantic_steps"] == 1
        # The primitive source owner receives the same exact action.
        c = owner.apply_pair_step(a)
        assert c is b
        assert ledger.counters["reverse_q19_source_step_publications"] == 2
    finally:
        owner.dispose()
    assert ledger.entries == ledger.nodes == 0


def test_source_step_capacity_failure_rolls_back_before_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_SOURCE_STEP", raising=False)
    from number_compiler.sequences.reverse_add.execution import q19_source_step

    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, (6, 9) * 1024, base=10)
    try:
        a = owner.publish_broadword_source(1)
        before = len(owner.arena.nodes)

        def refuse(arena: LedgerSLPArena, *args: object) -> int:
            arena.terminal(999)  # simulate an unpublished new interner row
            raise BlockContextBudgetExceeded("source-step capacity")

        monkeypatch.setattr(q19_source_step, "source_step_root", refuse)
        try_source_step = cast(
            Callable[[object], int | None],
            private_test_attribute(owner, "_try_source_step_root"),
        )
        assert try_source_step(a) is None
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_SOURCE_STEP", "1")
        assert try_source_step(a) is None
        assert len(owner.arena.nodes) == before
        assert ledger.counters.get("reverse_q19_source_step_publications", 0) == 0
        b = owner.publish_broadword_source(2)
        assert b.pair_width == 2049
    finally:
        owner.dispose()
    assert ledger.entries == ledger.nodes == 0

"""Independent controls for the physical-to-centered binary source cut."""

from __future__ import annotations

from collections.abc import Callable, Generator
from typing import cast

import pytest
from number_compiler.arithmetic.carry.alternating_source import (
    project_alternating_return,
)

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.antihydra import integer_source_grammar
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm
from tests.support.oeis import oeis_rows
from tests.support.private_attributes import private_test_attribute


def _center(arena: LedgerSLPArena, root: int, reserve: Callable[[int], None]) -> int:
    operation = cast(
        Callable[[LedgerSLPArena, int, Callable[[int], None]], int],
        private_test_attribute(integer_source_grammar, "_center"),
    )
    return operation(arena, root, reserve)


def test_centered_binary_source_matches_literal_odd_return() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "binary-borrow", "antihydra_test")
    try:
        for source_h in range(2, 514, 2):
            root = arena.concat_many(
                arena.terminal((source_h >> shift) & 1)
                for shift in range(source_h.bit_length())
            )
            centered = _center(arena, root, lambda _bits: None)
            result = project_alternating_return(
                arena, centered, 16, primes=(7, 11, 13), reserve_bits=lambda _bits: None
            )
            source_d = source_h - 1
            numerator = 3 * source_d + 1
            exponent = (numerator & -numerator).bit_length() - 1
            unit = numerator >> exponent
            assert (result.exponent, result.source_low, result.unit) == (
                exponent,
                source_d % (1 << 16),
                unit % (1 << 16),
            )
            assert result.source_residues == tuple(source_d % p for p in (7, 11, 13))
            assert result.unit_residues == tuple(unit % p for p in (7, 11, 13))
    finally:
        arena.dispose()


@pytest.mark.parametrize(
    ("tail", "delta", "unit"),
    (((0, 1, 0), 0, 7), ((0, 0, 1), 0, 13), ((1, 0, 1), 4, 1)),
)
def test_astronomical_centered_borrow_preserves_repeated_source(
    tail: tuple[int, ...],
    delta: int,
    unit: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger(max_nodes=256)
    arena = LedgerSLPArena(ledger, "binary-borrow-long", "antihydra_test")
    try:
        length = 1 << 4096
        common = arena.concat_many(
            (
                arena.terminal(0),
                arena.terminal(1),
                arena.repeat(
                    arena.concat_many((arena.terminal(1), arena.terminal(0))),
                    length - 1,
                ),
            )
        )
        root = arena.concat(
            common, arena.concat_many(arena.terminal(bit) for bit in tail)
        )

        def forbidden(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("expanded complete source")

        monkeypatch.setattr(LedgerSLPArena, "materialize", forbidden)
        before = len(arena.nodes)
        centered = _center(arena, root, lambda _bits: None)
        result = project_alternating_return(
            arena, centered, 16, primes=(7, 11, 13), reserve_bits=lambda _bits: None
        )
        assert result.exponent == 2 * length + delta
        assert result.unit == unit
        assert result.unit_residues == tuple(unit % p for p in (7, 11, 13))
        assert len(arena.nodes) - before <= 8
        assert result.grammar_nodes <= 8
    finally:
        arena.dispose()


def test_centered_binary_borrow_rejects_incomplete_all_zero_source() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "binary-borrow-zero", "antihydra_test")
    try:
        root = arena.repeat(arena.terminal(0), 1 << 4096)
        with pytest.raises(ValueError, match="complete positive physical source"):
            _center(arena, root, lambda _bits: None)
    finally:
        arena.dispose()


@pytest.mark.parametrize("returns", (3, 4))
def test_source_issued_opening_reads_oeis_without_chronological_steps(
    returns: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_BINARY_SOURCE", "1")

    def no_physical_steps(
        _self: object, _source: int, width: int, _scratch: object
    ) -> tuple[()]:
        if width:
            raise AssertionError("opened a covered chronological source step")
        return ()

    monkeypatch.setattr(
        AntihydraArithmeticImageWorkspace, "punctured_steps", no_physical_steps
    )
    term = AntihydraArithmeticTerm(returns, max_state_bits=16, shared_cache=False)
    assert term.value() == dict(oeis_rows("A386792"))[returns]
    assert term.ledger.counters["antihydra_opening_binary_actions"] == 1
    assert term.ledger.counters["antihydra_opening_binary_ticks"] == returns


@pytest.mark.parametrize("returns", (3, 4))
def test_opening_binary_capacity_refusal_uses_exact_fallback(
    returns: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_BINARY_SOURCE", "1")

    def refuse(*_args: object, **_kwargs: object) -> None:
        raise BlockContextBudgetExceeded("injected binary grammar capacity refusal")

    monkeypatch.setattr(integer_source_grammar, "_center", refuse)
    term = AntihydraArithmeticTerm(returns, max_state_bits=16, shared_cache=False)
    assert term.value() == dict(oeis_rows("A386792"))[returns]
    assert term.ledger.counters.get("antihydra_opening_binary_actions", 0) == 0
    audit = audit_registered_payloads(term.ledger)
    assert audit.unknown_payloads == audit.forbidden_future_payloads == 0


def test_source_issued_opening_continues_from_authenticated_endpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_BINARY_SOURCE", "1")
    original = AntihydraArithmeticImageWorkspace.punctured_steps
    requests: list[tuple[int, int]] = []

    def record(
        self: AntihydraArithmeticImageWorkspace,
        source: int,
        width: int,
        scratch: RunArithmeticWorkspace,
        *,
        repeat_only: bool = False,
    ) -> Generator[tuple[int, int, int, int, int], None, None]:
        requests.append((source, width))
        return original(self, source, width, scratch, repeat_only=repeat_only)

    monkeypatch.setattr(AntihydraArithmeticImageWorkspace, "punctured_steps", record)
    term = AntihydraArithmeticTerm(7, max_state_bits=16, shared_cache=False)
    assert term.value() == dict(oeis_rows("A386792"))[7]
    assert (40, 3) in requests
    assert (8, 7) not in requests
    assert term.ledger.counters["antihydra_opening_binary_ticks"] == 4

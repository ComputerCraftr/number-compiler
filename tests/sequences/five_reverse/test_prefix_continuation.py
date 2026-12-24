"""A target guard is reissued only from a checked physical source pair."""

from dataclasses import replace

import pytest

from number_compiler import FiveReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.five_reverse.ports import (
    FiveBorderPort,
    FiveSourceTransfer,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_same_owner_reissues_one_exact_target_guard() -> None:
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        assert receipt.target == 31200255
        assert receipt.initial.initial_nonoverlap_clearance == 3
        assert receipt.target_guard.initial_nonoverlap_clearance == 4
        assert receipt.initial.exact_prefix == 312
        assert receipt.target_guard.exact_prefix == 280
        assert receipt.transfer.steps == 2
        assert tuple(row.physical_tick for row in receipt.transfer.trace) == (0, 1)
        assert receipt.transfer.trace[0].target == receipt.transfer.trace[1].source
        assert isinstance(receipt.transfer.terminal_port, FiveBorderPort)
        assert receipt.transfer.terminal_port.high_digits == (3, 1, 2)
        assert receipt.transfer.terminal_port.low_digits == (5, 5, 2)
        assert not receipt.transfer.physical_repeat_certified
        assert not receipt.transfer.execution_authority
        receipt.validate(term)


def test_continuation_rejects_target_phase_clearance_and_port_mutations() -> None:
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as term:
        receipt = term.admit_prefix_continuation(3)
        assert receipt is not None
        port = receipt.transfer.terminal_port
        assert isinstance(port, FiveBorderPort)
        mutations = (
            replace(receipt, target=31200010),
            replace(
                receipt,
                target_guard=replace(
                    receipt.target_guard, initial_nonoverlap_clearance=3
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer,
                    start_phase=(receipt.transfer.start_phase + 1) % 45,
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer, terminal_port=replace(port, low_digits=(0, 1, 0))
                ),
            ),
            replace(
                receipt,
                transfer=replace(
                    receipt.transfer, terminal_port=replace(port, high_digits=(3, 1, 3))
                ),
            ),
        )
        for forged in mutations:
            with pytest.raises(ValueError, match="no longer matches"):
                forged.validate(term)
        with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=128) as foreign:
            with pytest.raises(ValueError, match="another owner"):
                receipt.validate(foreign)


def test_continuation_stops_at_first_guard_or_budget_refusal() -> None:
    with FiveReverseTerm(25801, 0, max_steps=4, max_state_bits=128) as term:
        assert term.admit_prefix_continuation(3) is None
    with FiveReverseTerm(2580003, 0, max_steps=3, max_state_bits=128) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="remaining step budget"):
            term.admit_prefix_continuation(3)


def test_intermediate_overflow_refuses_before_the_second_pair(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # The fourth value fits in 24 bits, but the third needs 25 bits.
    assert (31002, 100065, 2800005, 25000410, 7000260) == (
        31002,
        5 * int("31002"[::-1]),
        5 * int("100065"[::-1]),
        5 * int("2800005"[::-1]),
        5 * int("25000410"[::-1]),
    )
    original = FiveReverseTerm._next
    calls: list[int] = []

    def traced(owner: FiveReverseTerm, value: int) -> int:
        calls.append(value)
        return original(owner, value)

    monkeypatch.setattr(FiveReverseTerm, "_next", traced)
    with FiveReverseTerm(31002, 0, max_steps=4, max_state_bits=24) as term:
        assert term.admit_prefix_continuation(3) is None
    assert calls == [31002, 100065]


def test_initial_guard_refusal_does_not_open_the_transfer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def fail(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("rejected source opened a physical transfer")

    monkeypatch.setattr(FiveReverseTerm, "_source_transfer_reserved", fail)
    with FiveReverseTerm(31225, 0, max_steps=4, max_state_bits=128) as term:
        assert term.admit_prefix_continuation(3) is None


def test_registered_selected_width_uses_the_finite_continuation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = FiveReverseTerm._source_transfer_reserved
    calls: list[tuple[int, bool, bool]] = []

    def traced(
        owner: FiveReverseTerm, steps: int, trace: bool, target: list[int] | None = None
    ) -> FiveSourceTransfer:
        calls.append((steps, trace, target is not None))
        return original(owner, steps, trace, target)

    monkeypatch.setattr(FiveReverseTerm, "_source_transfer_reserved", traced)
    compiler = NumberCompiler()
    query = FiveReverseTermQuery(4, seed=2580003, max_steps=4, max_state_bits=128)
    selected = compiler.project_reversal_phase(query, LucasPhaseDemand(4), "birth")
    assert isinstance(selected, SelectedWidth)
    assert selected.residue_mod9 == 3
    assert selected.physical_admission_steps == 2
    assert calls == [(2, True, True)]
    later = compiler.project_reversal_phase(query, LucasPhaseDemand(4, 2), "birth")
    assert isinstance(later, SelectedWidth)
    assert later.residue_mod9 == 2
    assert later.physical_admission_steps == 2
    refused = compiler.project_reversal_phase(
        FiveReverseTermQuery(4, seed=25801, max_steps=4, max_state_bits=128),
        LucasPhaseDemand(4),
        "birth",
    )
    assert isinstance(refused, SelectedWidth)
    assert refused.residue_mod9 is None
    assert refused.physical_admission_steps == 2
    with FiveReverseTerm(2580003, 0, max_steps=4, max_state_bits=30) as term:
        assert term.admit_prefix_continuation(3) is None
    with FiveReverseTerm(2580003, 1, max_steps=5, max_state_bits=128) as term:
        with pytest.raises(ValueError, match="original source phase"):
            term.admit_prefix_continuation(3)

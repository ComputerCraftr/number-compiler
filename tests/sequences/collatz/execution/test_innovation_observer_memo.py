from dataclasses import replace
from typing import cast

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.carry_boundary.border_identity import (
    ENTRY_89_AT_NINE,
    ENTRY_421,
    PATH_630,
)
from number_compiler.sequences.collatz.carry_boundary.boundary_macros import (
    CollatzBoundaryMacro,
    select_boundary_macro,
)
from number_compiler.sequences.collatz.carry_boundary.innovation_future_moore import (
    innovation_future_moore,
)
from number_compiler.sequences.collatz.carry_boundary.innovation_temporal_tape import (
    InnovationObserverMemo,
    innovation_macro_tape,
    innovation_moore_clock,
    observed_innovation_macro_tape,
)
from tests.support.ledger_failures import assert_constructor_rollback


def _macro() -> CollatzBoundaryMacro:
    macro = select_boundary_macro(164, 7)
    assert macro is not None
    return macro


def test_observer_memo_reuses_only_within_its_ledger_scope() -> None:
    ledger = ResourceLedger()
    memo = InnovationObserverMemo(ledger)
    try:
        first = innovation_macro_tape(_macro(), 49, memo=memo)
        hits_before = ledger.counters["collatz_query_local_innovation_observer_hits"]
        second = observed_innovation_macro_tape(_macro(), 49, ledger=ledger, memo=memo)
        assert second == first
        assert (
            ledger.counters["collatz_query_local_innovation_observer_hits"]
            > hits_before
        )
        assert "no cross-query retention" in str(first["cache_scope"])
    finally:
        memo.dispose()

    assert ledger.entries == 0
    assert ledger.nodes == 0
    memo_owner = next(
        row.owner for row in ledger.inventory() if row.role == "query_memo"
    )
    assert ledger.inventory_owner(memo_owner).disposed
    assert memo.scratch_disposed
    with pytest.raises(RuntimeError, match="closed"):
        innovation_macro_tape(_macro(), 49, memo=memo)


def test_observer_budget_refuses_before_constructing_the_clock(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger(max_nodes=1)
    memo = InnovationObserverMemo(ledger)

    def forbidden(*_args: object, **_kwargs: object) -> tuple[str, ...]:
        raise AssertionError("clock construction ran before budget admission")

    monkeypatch.setattr(
        "number_compiler.sequences.collatz.carry_boundary.innovation_temporal_tape._core_symbols",
        forbidden,
    )
    try:
        with pytest.raises(BlockContextBudgetExceeded):
            innovation_moore_clock(ENTRY_421, 7, memo=memo)
    finally:
        memo.dispose()
    assert ledger.nodes == 0
    assert ledger.entries == 0


@pytest.mark.parametrize("bad_phase", (True, 1.0))
def test_phase_inputs_reject_aliasing_bool_and_float_values(bad_phase: object) -> None:
    clock = innovation_moore_clock(PATH_630, 7)
    with pytest.raises(TypeError, match="innovation phase"):
        clock.class_id(cast(int, bad_phase))
    with pytest.raises(TypeError, match="innovation phase"):
        clock.advance(cast(int, bad_phase), 0)
    with pytest.raises(TypeError, match="innovation phase"):
        clock.powered(cast(int, bad_phase), 0)

    future = innovation_future_moore(7)
    with pytest.raises(TypeError, match="innovation phase"):
        future.global_id(PATH_630, cast(int, bad_phase))
    with pytest.raises(TypeError, match="innovation phase"):
        future.finite_id(PATH_630, cast(int, bad_phase), 0)
    with pytest.raises(TypeError, match="finite Moore control ID"):
        future.finite_representative(0, cast(int, bad_phase))


def test_finite_refinement_uses_global_quotient_dimensions() -> None:
    future = innovation_future_moore(49)
    assert future.class_count == len(future.global_outputs)
    assert future.finite_count(8) > 0
    clock = innovation_moore_clock(ENTRY_421, 49)
    control = future.global_id(ENTRY_421, 10)
    finite_id = future.finite_id(ENTRY_421, 10, 3)
    representative = future.finite_representative(3, finite_id)
    assert future.global_outputs[representative] == future.global_outputs[control]
    assert clock.class_id(10) >= 0


def test_finite_future_horizon_zero_is_the_unobserved_partition() -> None:
    future = innovation_future_moore(7)
    assert future.finite_count(0) == 1
    assert future.finite_id(ENTRY_421, 0, 0) == future.finite_id(ENTRY_89_AT_NINE, 6, 0)
    assert future.finite_count(1) == len(set(future.global_outputs))


def test_unissued_dataclass_copies_cannot_alias_or_poison_memo_keys() -> None:
    ledger = ResourceLedger()
    memo = InnovationObserverMemo(ledger)
    try:
        future = innovation_future_moore(7, memo=memo)
        count = future.finite_count(1, memo=memo)
        forged_future = replace(future, global_outputs=((),))
        with pytest.raises(ValueError, match="not issued"):
            forged_future.finite_count(1, memo=memo)
        assert future.finite_count(1, memo=memo) == count

        clock = innovation_moore_clock(PATH_630, 7, memo=memo)
        forged_clock = replace(clock, outputs=((),))
        with pytest.raises(ValueError, match="not issued"):
            forged_clock.class_id(0)
        assert clock.class_id(0) >= 0
    finally:
        memo.dispose()


def test_issued_observer_tables_reject_mutated_cached_roots() -> None:
    ledger = ResourceLedger()
    memo = InnovationObserverMemo(ledger)
    try:
        clock = innovation_moore_clock(PATH_630, 7, memo=memo)
        original_outputs = clock.outputs
        object.__setattr__(clock, "outputs", tuple(() for _ in original_outputs))
        with pytest.raises(ValueError, match="not issued"):
            clock.class_id(0)
        object.__setattr__(clock, "outputs", original_outputs)
        assert innovation_moore_clock(PATH_630, 7, memo=memo) is clock
        assert clock.class_id(0) >= 0

        copied_outputs = tuple(value for value in original_outputs)
        assert copied_outputs == original_outputs
        assert copied_outputs is not original_outputs
        object.__setattr__(clock, "outputs", copied_outputs)
        with pytest.raises(ValueError, match="not issued"):
            clock.class_id(0)
        object.__setattr__(clock, "outputs", original_outputs)

        future = innovation_future_moore(7, memo=memo)
        original_successors = future.global_successors
        object.__setattr__(future, "global_successors", (*original_successors, 0))
        with pytest.raises(ValueError, match="not issued"):
            future.global_id(PATH_630, 0, memo=memo)
        object.__setattr__(future, "global_successors", original_successors)
        assert innovation_future_moore(7, memo=memo) is future
        assert future.global_id(PATH_630, 0, memo=memo) >= 0

        original_outputs = future.global_outputs
        copied_outputs = tuple(value for value in original_outputs)
        assert copied_outputs == original_outputs
        assert copied_outputs is not original_outputs
        object.__setattr__(future, "global_outputs", copied_outputs)
        with pytest.raises(ValueError, match="not issued"):
            future.global_id(PATH_630, 0, memo=memo)
        object.__setattr__(future, "global_outputs", original_outputs)
    finally:
        memo.dispose()


def test_observer_memo_constructor_rolls_back_registered_owners(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    initial_inventory = len(ledger.inventory())
    original_register_root = ledger.register_execution_root

    def fail_observer_root(root: object) -> None:
        if type(root) is InnovationObserverMemo:
            raise RuntimeError("injected observer root registration failure")
        original_register_root(root)

    monkeypatch.setattr(ledger, "register_execution_root", fail_observer_root)
    with pytest.raises(RuntimeError, match="injected observer root"):
        InnovationObserverMemo(ledger)

    created = ledger.inventory()[initial_inventory:]
    assert len(created) == 2
    assert_constructor_rollback(ledger, initial_inventory)

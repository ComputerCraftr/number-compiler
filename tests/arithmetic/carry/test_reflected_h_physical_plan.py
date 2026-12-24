"""The periodic inlet lease cannot be replayed or rebound to another query."""

from collections.abc import Callable
from dataclasses import replace
from typing import cast

import pytest

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.carry import reflected_h_power
from number_compiler.arithmetic.carry.reflected_h_slp_summary import (
    exact_periodic_cell_source,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_carry as keys
from tests.support.private_attributes import private_test_attribute


def _seed() -> int:
    unit = (10**8 - 1) // 137
    return int(unit * ((10 ** (8 * 64) - 1) // (10**8 - 1)))


def _automatic_disabled(*_args: object, **_kwargs: object) -> bool:
    return False


def _admission_kernels(*_args: object, **_kwargs: object) -> tuple[None, None]:
    return None, None


@pytest.mark.parametrize("multiplier", [2, 5])
def test_periodic_plan_binds_source_phase_geometry_and_live_owner(
    monkeypatch: pytest.MonkeyPatch, multiplier: int
) -> None:
    seed, generation, cap = _seed(), 257, 4096
    ledger = ResourceLedger()
    owner = ledger.register("periodic-plan", "scratch")
    other = ledger.register("periodic-plan-other", "scratch")
    source_identity = object()
    max_steps = generation + 1
    calls = 0
    original = cast(
        Callable[[int, int, int, int], tuple[tuple[int, ...], int]],
        private_test_attribute(reflected_h_power, "_admit_padded_h_inlet"),
    )

    def capture(*args: int) -> tuple[tuple[int, ...], int]:
        nonlocal calls
        calls += 1
        return original(*args)

    monkeypatch.setattr(reflected_h_power, "_admit_padded_h_inlet", capture)
    monkeypatch.setattr(reflected_h_power, "periodic_kernels", _admission_kernels)
    monkeypatch.setattr(
        reflected_h_power, "automatic_five_periodic_requested", _automatic_disabled
    )
    try:
        with reflected_h_power.native_periodic_source_plan(
            seed,
            generation,
            multiplier,
            cap,
            ledger,
            owner,
            source_identity=source_identity,
            max_steps=max_steps,
        ) as plan:
            assert plan is not None
            assert calls == 1
            assert ledger.counters[keys.REFLECTED_H_PERIODIC_PLAN_PREPARATIONS] == 1
            plan.validate(
                seed,
                generation,
                multiplier,
                cap,
                ledger,
                owner,
                source_identity,
                max_steps,
            )
            with pytest.raises(ValueError, match="plan binding"):
                plan.validate(
                    seed,
                    generation,
                    multiplier,
                    cap,
                    ledger,
                    owner,
                    object(),
                    max_steps,
                )
            with pytest.raises(ValueError, match="plan binding"):
                plan.validate(
                    seed,
                    generation,
                    multiplier,
                    cap,
                    ledger,
                    owner,
                    source_identity,
                    generation,
                )
            arena = LedgerSLPArena(ledger, "periodic-plan", "grammar")
            try:
                with monkeypatch.context() as scoped:

                    def unexpected_scan(*_args: object) -> None:
                        raise AssertionError("repeated periodic source scan")

                    scoped.setattr(
                        reflected_h_power,
                        "_observed_periodic_cell_parts",
                        unexpected_scan,
                    )
                    root = exact_periodic_cell_source(arena, plan.cells, plan.parts)
                assert arena.materialize(root) == plan.cells
            finally:
                arena.dispose()
            wrong_requests: list[tuple[int, int, int, int, ResourceLedger, int]] = [
                (seed + 1, generation, multiplier, cap, ledger, owner),
                (seed, generation + 1, multiplier, cap, ledger, owner),
                (seed, generation, 7 - multiplier, cap, ledger, owner),
                (seed, generation, multiplier, cap - 1, ledger, owner),
                (seed, generation, multiplier, cap, ledger, other),
            ]
            for args in wrong_requests:
                with pytest.raises(ValueError, match="plan binding"):
                    plan.validate(*args, source_identity, max_steps)
            for damaged in (
                replace(plan, cells=plan.cells + (0,)),
                replace(plan, parts=(plan.parts[0] + 1, plan.parts[1], plan.parts[2])),
                replace(plan, horizon=plan.horizon + 1),
                replace(plan, issuer=object()),
            ):
                with pytest.raises(ValueError, match="plan binding"):
                    damaged.validate(
                        seed,
                        generation,
                        multiplier,
                        cap,
                        ledger,
                        owner,
                        source_identity,
                        max_steps,
                    )
            horizon = plan.horizon
            object.__setattr__(plan, "horizon", horizon + 1)
            with pytest.raises(ValueError, match="plan binding"):
                plan.validate(
                    seed,
                    generation,
                    multiplier,
                    cap,
                    ledger,
                    owner,
                    source_identity,
                    max_steps,
                )
            object.__setattr__(plan, "horizon", horizon)
            binding = plan.binding
            object.__setattr__(plan, "binding", tuple(list(binding)))
            with pytest.raises(ValueError, match="plan binding"):
                plan.validate(
                    seed,
                    generation,
                    multiplier,
                    cap,
                    ledger,
                    owner,
                    source_identity,
                    max_steps,
                )
            object.__setattr__(plan, "binding", binding)
            with pytest.raises(ValueError, match="plan binding"):
                reflected_h_power.padded_h_execute_slp(
                    seed + 1,
                    generation,
                    multiplier,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=cap,
                    emit=lambda _arena, _root, _even: 0,
                    _periodic_plan=plan,
                    _plan_source_identity=source_identity,
                    _plan_max_steps=max_steps,
                )
            assert keys.REFLECTED_H_PERIODIC_PLAN_REUSES not in ledger.counters
        with pytest.raises(ValueError, match="plan binding"):
            plan.validate(
                seed,
                generation,
                multiplier,
                cap,
                ledger,
                owner,
                source_identity,
                max_steps,
            )
        plan.lease.active = True
        with pytest.raises(ValueError, match="plan binding"):
            plan.validate(
                seed,
                generation,
                multiplier,
                cap,
                ledger,
                owner,
                source_identity,
                max_steps,
            )
        with reflected_h_power.native_periodic_source_plan(
            seed, generation, multiplier, seed.bit_length(), ledger, owner
        ) as refused:
            assert refused is None
        assert calls == 1
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(other)
        ledger.mark_disposed(owner)


@pytest.mark.parametrize("multiplier", [2, 5])
def test_public_owner_reuses_one_plan_and_matches_physical_endpoint(
    monkeypatch: pytest.MonkeyPatch, multiplier: int
) -> None:
    from number_compiler import (
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        NumberCompiler,
    )
    from number_compiler.api.reverse_payloads import (
        DoubleReverseTermPayload,
        FiveReverseTermPayload,
    )

    def sweep(values: tuple[int, ...], count: int) -> tuple[int, ...]:
        for _ in range(count):
            values = tuple(
                reflected_h_power.padded_h_cell(
                    values[i - 1] if i else 0, cell, multiplier
                )
                for i, cell in enumerate(values)
            )
        return values

    def batch(word: bytes, count: int) -> tuple[bytes, int, int]:
        values = tuple(word)
        for _ in range(count):
            values = tuple(
                reflected_h_power.padded_h_cell(values[i - 1], cell, multiplier)
                for i, cell in enumerate(values)
            )
        return bytes(values), count, 0

    def edges(left: bytes, right: bytes, count: int) -> tuple[bytes, bytes]:
        return (
            bytes(sweep(tuple(left), count)),
            bytes(sweep(tuple(right) + (0,) * count, count)[count:]),
        )

    def simulated_kernels(
        *_args: object, **_kwargs: object
    ) -> tuple[
        Callable[[bytes, int], tuple[bytes, int, int]],
        Callable[[bytes, bytes, int], tuple[bytes, bytes]],
    ]:
        return batch, edges

    monkeypatch.setattr(reflected_h_power, "periodic_kernels", simulated_kernels)
    monkeypatch.setattr(
        reflected_h_power, "automatic_five_periodic_requested", _automatic_disabled
    )
    seed, ticks = _seed(), 257
    expected = seed
    for _ in range(ticks):
        expected = multiplier * int(str(expected)[::-1])
    query = DoubleReverseTermQuery if multiplier == 2 else FiveReverseTermQuery
    compiler = NumberCompiler(shared_cache=False)
    try:
        term = compiler.project(query(ticks, seed=seed, max_state_bits=4096))
        payload = term.payload
        assert isinstance(payload, (DoubleReverseTermPayload, FiveReverseTermPayload))
        try:
            assert term.materialize(max_bits=4096) == expected
            counts = payload.term.resource_ledger.counters
            assert counts[keys.REFLECTED_H_PERIODIC_PLAN_PREPARATIONS] == 1
            assert counts[keys.REFLECTED_H_PERIODIC_PLAN_REUSES] == 1
            assert counts[keys.REFLECTED_H_CYCLIC_NATIVE_BATCHES] > 0
        finally:
            payload.term.dispose()
    finally:
        compiler.clear_powered_cache()


@pytest.mark.parametrize("multiplier", [2, 5])
def test_public_owner_keeps_first_physical_budget_refusal(multiplier: int) -> None:
    from number_compiler import (
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        NumberCompiler,
    )
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    seed = _seed()
    assert (multiplier * int(str(seed)[::-1])).bit_length() > seed.bit_length()
    query = DoubleReverseTermQuery if multiplier == 2 else FiveReverseTermQuery
    compiler = NumberCompiler(shared_cache=False)
    try:
        with pytest.raises(BlockContextBudgetExceeded):
            term = compiler.project(
                query(257, seed=seed, max_state_bits=seed.bit_length())
            )
            term.materialize(max_bits=seed.bit_length())
    finally:
        compiler.clear_powered_cache()

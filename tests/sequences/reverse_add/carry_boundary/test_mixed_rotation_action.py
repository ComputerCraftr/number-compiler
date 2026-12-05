"""Exact frame, endpoint and phase-cocycle checks of the executing Q19 bank."""

from __future__ import annotations

import random
from typing import Never

import pytest

from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
    ReversePairOutputOccurrence,
)
from number_compiler.sequences.reverse_add.carry_boundary.mixed_periodic_bank import (
    ControlledMixedBank,
    IncompleteMixedBorder,
    MixedPeriodicCore,
)
from number_compiler.sequences.reverse_add.execution import temporal_seed_morphism
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)
from tests.support.private_attributes import private_test_attribute


def _fiber(
    owner: ReversePairQ19OutputOwner, seed: int, occurrence: ReversePairOutputOccurrence
) -> temporal_seed_morphism.Q19WordFiber:
    action = private_test_attribute(temporal_seed_morphism, "_fiber")
    assert callable(action)
    result: object = action(owner, seed, occurrence)
    assert isinstance(result, temporal_seed_morphism.Q19WordFiber)
    return result


@pytest.mark.parametrize("pattern", ((0, 1), (1, 0), (1,), (0, 0, 1)))
def test_canonical_mixed_actions_preserve_complete_ordered_frames(
    pattern: tuple[int, ...],
) -> None:
    rng = random.Random(43)
    admitted = 0
    for _ in range(60):
        word = tuple(rng.randrange(19) for _ in range(rng.randint(2, 7)))
        steps = rng.randrange(1, 90)
        try:
            source = MixedPeriodicCore(word)
            bank = ControlledMixedBank(source, pattern, max_states=256)
            action = bank.power(steps)
        except IncompleteMixedBorder:
            continue
        current = source
        for tick in range(steps):
            current, frame = current.advance(pattern[tick % len(pattern)])
            assert action.at(tick) == frame
        assert action.target == current
        assert len({s.coefficients for s in bank.states}) == len(bank.states)
        assert all(
            s.coefficients
            == min(s.coefficients[i:] + s.coefficients[:i] for i in range(s.period))
            for s in bank.states
        )
        admitted += 1
    assert admitted >= (1 if pattern == (1,) else 10)


def test_macro_rotation_return_does_not_build_ordered_orbit() -> None:
    source = MixedPeriodicCore((14, 15, 13, 7, 5, 7, 10, 1))
    pattern = (1, 0)
    # The ordered physical macro orbit has 275 states, but rotation-normalized
    # actions require only 37. A budget of 37 must therefore suffice.
    bank = ControlledMixedBank(source, pattern, max_states=37)
    assert len(bank.states) == 37
    action = bank.power(10**12 + 1)
    assert action.orbit_states == 37
    current = source
    for i in range(600):
        current, frame = current.advance(pattern[i % 2])
        assert action.at(i) == frame
    # Independently reduce the complete finite ordered macro orbit for a far
    # endpoint; this is a test oracle, never an executing production path.
    seen: dict[MixedPeriodicCore, int] = {}
    states: list[MixedPeriodicCore] = []
    current = source
    while current not in seen:
        seen[current] = len(states)
        states.append(current)
        for bit in pattern:
            current, _ = current.advance(bit)
    assert len(states) == 275
    start = seen[current]
    blocks, rem = divmod(action.steps, len(pattern))
    if blocks >= len(states):
        blocks = start + (blocks - start) % (len(states) - start)
    current = states[blocks]
    for bit in pattern[:rem]:
        current, _ = current.advance(bit)
    assert action.target == current


def test_same_issued_q19_word_effect_reused_at_distinct_generations(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.reverse_add.execution import (
        temporal_seed_morphism as morphism,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )

    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, (0,), base=10)
    try:
        first = owner.initial
        image = _fiber(owner, 0, first)
        target = owner.apply_pair_step(first)
        assert (
            target.root == first.root and target.temporal_steps != first.temporal_steps
        )

        def reject(*args: object, **kwargs: object) -> Never:
            raise AssertionError("same semantic word effect was folded again")

        monkeypatch.setattr(morphism, "fold_slp_dag", reject)
        next_image = _fiber(owner, 0, target)
        assert next_image.residue99 == image.residue99 == 0
        assert next_image.occurrence is target
        assert len(owner.word_fiber_cache) == 1
    finally:
        owner.dispose()


def test_word_image_rejects_same_width_mod99_cross_owner_swap() -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.payload_audit import audit_registered_payloads
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )

    left = ReversePairQ19OutputOwner(ResourceLedger(), (4, 9), base=10)
    right = ReversePairQ19OutputOwner(ResourceLedger(), (1, 2, 1), base=10)
    try:
        left_image = _fiber(left, 94, left.initial)
        right_image = _fiber(right, 121, right.initial)
        assert left_image.width == right_image.width == 3
        assert left_image.residue99 == right_image.residue99 == 44
        left_key, left_entry = next(iter(left.word_fiber_cache.items()))
        right_entry = next(iter(right.word_fiber_cache.values()))
        left.word_fiber_cache[left_key] = right_entry
        try:
            assert audit_registered_payloads(left.ledger).forbidden_future_payloads > 0
            with pytest.raises(ValueError, match="binding"):
                _fiber(left, 94, left.initial)
        finally:
            left.word_fiber_cache[left_key] = left_entry
    finally:
        left.dispose()
        right.dispose()

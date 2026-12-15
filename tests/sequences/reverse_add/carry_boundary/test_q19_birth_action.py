"""Source-owned first-birth action and exact four-sheet support."""

from random import Random

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_one_birth_ingress as ingress,
)
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_birth_action import (
    atom,
    cauchy_support,
    compose,
    read_initial_birth,
    support,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def test_ordered_four_sheet_carry_action_matches_literal_guard() -> None:
    random = Random(196)
    for _ in range(288):
        n = random.randrange(8, 80)
        digits = (8, *(random.randrange(10) for _ in range(n - 2)), 9)
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
        try:
            limit = random.randrange(1, n)
            result = read_initial_birth(
                owner, owner.initial, digits[1] + digits[-2], limit
            )
            expected = ingress._first_birth_at(
                n, digits.__getitem__, digits[1] + digits[-2], limit
            )
            assert (result.carry, result.inspected) == expected[:2]
        finally:
            owner.dispose()
        assert ledger.entries == ledger.nodes == 0
    # A nonconstant four-sheet response may have two positive assignments.
    # Exact support must retain both outcomes despite even parity.
    found = False
    for a in range(19):
        for b in range(19):
            action = compose(atom(a), atom(b))
            for state in range(20):
                if support(action, state) == 3:
                    assert cauchy_support(action, state)[0] == 3
                    found = True
                    break
            if found:
                break
        if found:
            break
    assert found


def _digits_from_pairs(pairs: list[int]) -> tuple[int, ...]:
    return tuple(min(i, 9) for i in pairs) + tuple(
        i - min(i, 9) for i in reversed(pairs)
    )


def test_original_shared_birth_owner_without_pair_sweep(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    pairs = [17, 9] + [9] * 10_000 + [0, 5, 5]
    digits = _digits_from_pairs(pairs)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        expected = ingress.first_birth_inner_carry(digits, 10020)
        assert expected == (1, 10003)

        def forbidden(*args: object) -> None:
            raise AssertionError("opened individual mirrored pairs")

        monkeypatch.setattr(ingress, "_first_birth_at", forbidden)
        assert ingress.bound_first_birth_inlet(
            owner, owner.initial, digits, BorderTile(2, 80, 99), 2, 10020, enabled=True
        ) == (1, 10001)
        assert ledger.counters[keys.REVERSE_Q19_BIRTH_BLOCK_COMPOSITIONS] < 100
        assert ledger.counters[keys.REVERSE_Q19_BIRTH_CAUCHY_EVALS] > 0
        assert ingress.bound_first_birth_inlet(
            owner, owner.initial, digits, BorderTile(2, 80, 99), 2, 9000, enabled=True
        ) == (None, 9000)
    finally:
        owner.dispose()
    assert ledger.entries == ledger.nodes == 0


def _check_unrelated_tail(seed: int, *, clipped: bool) -> None:
    rng = Random(seed)
    pairs = [17, 9] + [0] * 12 + [rng.randrange(19) for _ in range(4096)]
    limit = 12 if clipped else len(pairs)
    digits = _digits_from_pairs(pairs)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        expected = ingress._first_birth_at(len(digits), digits.__getitem__, 9, limit)
        result = read_initial_birth(owner, owner.initial, 9, limit)
        assert (result.carry, result.inspected) == expected[:2]
        assert result.nodes < 64
        if not clipped:
            assert result.inspected < 12
        assert len(owner.arena.nodes) > 1000
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_clipped_birth_does_not_acquire_unrelated_source_tail() -> None:
    _check_unrelated_tail(915, clipped=True)


def test_unclipped_first_hit_does_not_open_unknown_right_subtree() -> None:
    _check_unrelated_tail(391, clipped=False)


def test_birth_power_finite_congruence() -> None:
    from number_compiler.sequences.reverse_add.carry_boundary.q19_birth_action import (
        reduce_birth_power,
    )

    rng = Random(901)
    identity = bytes(v for i in range(20) for v in (i, 228))

    def power(action: bytes, n: int) -> bytes:
        result = identity
        while n:
            if n & 1:
                result = compose(result, action)
            n >>= 1
            if n:
                action = compose(action, action)
        return result

    for i in range(80):
        # Arbitrary forward functions and backward four-sheet maps, not
        # merely a sampled sequence of physical birth actions.
        a = bytes(v for _ in range(20) for v in (rng.randrange(20), rng.randrange(256)))
        n = (1 << (4096 if i < 4 else 64)) + rng.randrange(10000)
        reduced = reduce_birth_power(n)
        assert reduced.bit_length() <= 32
        assert power(a, n) == power(a, reduced)
    assert all(reduce_birth_power(i) == i for i in range(80))

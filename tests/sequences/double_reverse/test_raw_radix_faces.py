"""Exact directed carry faces for the admitted decimal source owners."""

from collections.abc import Callable as NativeCallable
from dataclasses import replace
from random import Random
from typing import cast as native_cast

import pytest

from number_compiler.arithmetic.automata.mixed_radix_carry import compile_carry_support
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    EVEN_CUT,
    ODD_CUT,
    C0PointedDemand,
    C0PointedOwner,
)
from number_compiler.sequences.double_reverse.joined_cut_source import joined_projection
from number_compiler.sequences.five_reverse import quotients
from tests.validation.reversal.test_reflected_boundary_closure import literal_snapshots


def test_direct_masks_against_independent_cauchy_oracle() -> None:
    from number_compiler.arithmetic.automata.lucas_tensor import (
        BooleanFactor,
        contract_lucas_coefficient,
    )
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    def response(r: int, h: int) -> int:
        q, rem = divmod(2 * r + h, 5)
        return 1 << (4 * (5 * q + rem))

    low = contract_lucas_coefficient(
        (
            BooleanFactor((0, 1), tuple(1 << (40 * r) for r in range(4))),
            BooleanFactor((2,), (1, 1 << 200)),
            BooleanFactor(
                (0, 1, 2), tuple(response(r, h) for h in (0, 1) for r in range(4))
            ),
            *(BooleanFactor((i,), (-1, 1)) for i in range(3)),
        ),
        (0, 1, 2),
        prime=2,
        precision=400,
        max_work=60_000,
        max_width=12,
    )
    high = contract_lucas_coefficient(
        (
            BooleanFactor((), (1 << 160,)),
            BooleanFactor((0,), (1, 1 << 200)),
            BooleanFactor((0,), tuple(response(4, h) for h in (0, 1))),
            BooleanFactor((0,), (-1, 1)),
        ),
        (0,),
        prime=2,
        precision=400,
        max_work=60_000,
        max_width=12,
    )
    value = low.value + high.value
    atoms = [
        sum(1 << j for j in range(10) if (value >> (40 * i + 4 * j)) & 15)
        for i in range(10)
    ]
    for inverse in (False, True):
        mapped = atoms[:]
        if inverse:
            mapped = [0] * 10
            for i, bit in enumerate(atoms):
                mapped[bit.bit_length() - 1] = 1 << i
        debit = 4093 if inverse else 4083
        with pytest.raises(BlockContextBudgetExceeded):
            compile_carry_support(debit - 1, inverse=inverse)
        support = compile_carry_support(debit, inverse=inverse)
        assert support.work == debit
        assert support.direct_steps in (0, 178 if inverse else 168)
        assert compile_carry_support(debit, inverse=inverse).direct_steps == 0
        for r in range(32):
            for h in range(4):
                joint = 0
                for q in range(2):
                    for d in range(5):
                        if h & (1 << q) and r & (1 << d):
                            joint |= mapped[5 * q + d]
                assert support.joint[4 * r + h] == joint
                assert support.table[4 * r + h] == (
                    (int(bool(joint & 31)) | 2 * int(bool(joint >> 5))) << 5
                ) | ((joint & 31) | (joint >> 5))
                if h in (1, 2):
                    assert support.sheets[h - 1][r] == joint


@pytest.mark.requires_native
def test_raw_radix_windows_and_budget() -> None:
    call = getattr(reflected_multiply_module(), "raw_radix_faces", None)
    if not callable(call):
        pytest.skip("native radix face extension unavailable")
    random = Random(415)
    for m in (2, 5):
        support = compile_carry_support(60_000, inverse=m == 5)
        for r in range(32):
            for h in range(4):
                qmask = smask = joint = 0
                for a in range(5):
                    for b in range(2):
                        if r >> a & h >> b & 1:
                            if m == 2:
                                q, s = divmod(2 * a + b, 5)
                            else:
                                s, q = divmod(5 * b + a, 2)
                            joint |= 1 << (5 * q + s)
                            qmask |= 1 << q
                            smask |= 1 << s
                assert support.table[4 * r + h] == 32 * qmask + smask
                assert support.joint[4 * r + h] == joint
        for case in range(160):
            n = random.randrange(12, 100)
            seed = bytes(
                random.randrange(10) for _ in range(random.randrange(1, n + 1))
            )
            if case % 3 == 0:
                seed = b"\x01" if case % 2 else b"\x00"
            last = random.randrange(1, 64)
            first = random.randrange(last)
            x = list(seed) + [0] * (n - len(seed))
            snapshots = {0: bytes(x)}
            for t in range(1, last + 1):
                prev = [0] + x[:-1]
                if m == 2:
                    z = [2 * (a % 5) + b // 5 for a, b in zip(prev, x, strict=True)]
                    x = [
                        2 * (b % 5) + a // 5
                        for a, b in zip([0] + z[:-1], z, strict=True)
                    ]
                else:
                    z = [a // 2 + 5 * (b % 2) for a, b in zip(prev, x, strict=True)]
                    x = [
                        b // 2 + 5 * (a % 2)
                        for a, b in zip([0] + z[:-1], z, strict=True)
                    ]
                if t == first or t == last:
                    snapshots[t] = bytes(x)
            current_digits, previous_digits, u, v, refused, stats = native_cast(
                NativeCallable[
                    ..., tuple[bytes, bytes, int, int, bool, tuple[int, ...]]
                ],
                call,
            )(
                seed,
                support.table,
                m,
                2 * last,
                n - 8,
                8,
                0,
                2 * first,
                n - 10,
                10,
                1,
                1_000_000,
            )
            assert not refused
            assert (current_digits, previous_digits, u, v) == (
                snapshots[last][-8:],
                snapshots[first][-10:],
                snapshots[last][0],
                snapshots[first][1],
            )
            lost, other, _, _, refused, limited = native_cast(
                NativeCallable[
                    ..., tuple[bytes, bytes, int, int, bool, tuple[int, ...]]
                ],
                call,
            )(
                seed,
                support.table,
                m,
                2 * last,
                n - 8,
                8,
                0,
                2 * first,
                n - 10,
                10,
                1,
                1,
            )
            assert refused and not lost and not other and limited[0] <= 1
            assert stats[0] <= 1_000_000


@pytest.mark.requires_native
def test_admitted_rev10_residual_without_chronological_pairs(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = reflected_multiply_module()
    if not callable(getattr(module, "raw_radix_faces", None)):
        pytest.skip("native radix face extension unavailable")
    request = C0PointedDemand(1, 9967, 0, 4096, 4096)
    odd, even = (
        C0PointedOwner(
            replace(request, generation=shape.anchor),
            max_nodes=10000,
            max_cache_entries=20000,
        )
        for shape in (ODD_CUT, EVEN_CUT)
    )

    # Both offsets are large enough for the diagonal path. The older ABI
    # remains present only so native_faces can authenticate its capability.
    def forbidden(*args: object) -> None:
        raise AssertionError("chronological residual reopened")

    tick = 10267
    rows = literal_snapshots(1, {tick, tick + 1})
    growth = len(rows[tick + 1]) - len(rows[tick])
    j = 414 - growth
    assert odd.acquire_rail(9967, C0_CELL_CAP, window=(413, 415)) is not None
    assert even.acquire_rail(8712, C0_CELL_CAP, window=(413, 416)) is not None
    monkeypatch.setattr(module, "suffix_residual", forbidden)
    x = odd.acquire_rail(tick, C0_CELL_CAP, window=(j, j + 2))
    assert x is not None
    y = even.acquire_rail(tick + 1, C0_CELL_CAP - x.cells, window=(413, 416))
    assert y is not None
    cut = joined_projection(tick, x, y)
    assert cut.low_pair == tuple(map(int, rows[tick][::-1][j : j + 2]))
    assert cut.high_pair == tuple(map(int, rows[tick][413:415]))
    assert x.cells + y.cells <= C0_CELL_CAP
    for owner in (odd, even):
        assert owner.ledger.counters[keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_WORK] > 0


@pytest.mark.requires_native
def test_inverse_carry_moving_cut_under_existing_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if not callable(getattr(reflected_multiply_module(), "raw_radix_faces", None)):
        pytest.skip("native radix face extension unavailable")

    def forbidden(*args: object) -> None:
        raise AssertionError("packed chronological H loop reopened")

    monkeypatch.setattr(quotients, "_h_packed_power", forbidden)
    value = 196
    costs: list[int] = []
    for tick in range(1, 2002):
        value = 5 * int(str(value)[::-1])
        if tick in (1401, 1601, 1901, 2001):
            costs.clear()
            assert (
                quotients.physical_low_band_from_h(
                    196, tick, 4, charge_actions=costs.append
                )
                == value % 10000
            )
            assert 0 < sum(costs) <= quotients.MAX_MOVING_CUT_DIGIT_ACTIONS
    costs.clear()
    value = 196
    for _ in range(2101):
        value = 5 * int(str(value)[::-1])
    assert (
        quotients.physical_low_band_from_h(196, 2101, 4, charge_actions=costs.append)
        == value % 10000
    )
    assert sum(costs) <= quotients.MAX_MOVING_CUT_DIGIT_ACTIONS
    with pytest.raises(quotients.MovingCutBudgetExceeded):
        quotients.physical_low_band_from_h(196, 2101, 4, max_digit_actions=400_000)


@pytest.mark.requires_native
@pytest.mark.parametrize("m", (2, 5))
def test_disjoint_raw_face_dependency_cones(m: int) -> None:
    call = getattr(reflected_multiply_module(), "raw_radix_faces", None)
    if not callable(call):
        pytest.skip("native radix face extension unavailable")
    rng = Random(782)
    seed = bytes(rng.randrange(10) for _ in range(600))
    x = list(seed)
    for _ in range(10):
        prev = [0] + x[:-1]
        if m == 2:
            z = [2 * (a % 5) + b // 5 for a, b in zip(prev, x, strict=True)]
            x = [2 * (b % 5) + a // 5 for a, b in zip([0] + z[:-1], z, strict=True)]
        else:
            z = [a // 2 + 5 * (b % 2) for a, b in zip(prev, x, strict=True)]
            x = [b // 2 + 5 * (a % 2) for a, b in zip([0] + z[:-1], z, strict=True)]
    current, _prior, u, _v, refused, stats = native_cast(
        NativeCallable[..., tuple[bytes, bytes, int, int, bool, tuple[int, ...]]], call
    )(seed, b"", m, 20, 590, 4, 0, -1, 0, 0, 0, 1_000_000)
    assert not refused and current == bytes(x[590:594]) and u == x[0]
    # The middle interval cannot influence either demanded port in twenty
    # layers. A genuine one-unit-short budget must still refuse.
    assert stats[3] < 2000
    result = native_cast(
        NativeCallable[..., tuple[bytes, bytes, int, int, bool, tuple[int, ...]]], call
    )(seed, b"", m, 20, 590, 4, 0, -1, 0, 0, 0, stats[0] - 1)
    assert result[4] and not result[0]


@pytest.mark.requires_native
def test_long_singleton_uses_exact_gate_before_factor_compilation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata import mixed_radix_carry

    if not callable(getattr(reflected_multiply_module(), "raw_radix_faces", None)):
        pytest.skip("native radix face extension unavailable")
    original = mixed_radix_carry.compile_carry_support
    calls: list[bool] = []

    def checked(
        max_work: int, *, inverse: bool = False
    ) -> mixed_radix_carry.CarrySupport:
        calls.append(inverse)
        return original(max_work, inverse=inverse)

    monkeypatch.setattr(mixed_radix_carry, "compile_carry_support", checked)
    charges: list[int] = []
    assert (
        quotients.physical_low_band_from_h(196, 2001, 4, charge_actions=charges.append)
        == 7635
    )
    assert calls == [True]
    calls.clear()
    charges.clear()
    assert (
        quotients.physical_low_band_from_h(196, 2101, 4, charge_actions=charges.append)
        == 3135
    )
    assert calls == []
    assert sum(charges) < 490_004
    with pytest.raises(quotients.MovingCutBudgetExceeded):
        quotients.physical_low_band_from_h(
            196, 2101, 4, max_digit_actions=sum(charges) - 1
        )

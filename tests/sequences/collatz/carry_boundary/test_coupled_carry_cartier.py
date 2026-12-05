"""Independent controls for coupled affine carry observations."""

from collections.abc import Callable
from math import comb
from random import Random

import pytest

from number_compiler.arithmetic.fields import dyadic_unit_phase
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.carry_boundary import centered_carry_future
from number_compiler.sequences.collatz.carry_boundary.coupled_carry_cartier import (
    CarryBit,
    first_positive_zero,
)
from number_compiler.sequences.collatz.carry_boundary.future_carry_bellman import (
    centered_carry_hermite,
    centered_carry_signal,
)
from tests.support.private_attributes import private_test_attribute


def _first_subgroup_even(
    source: int,
    boundaries: list[int],
    width: int,
    stride: int,
    horizon: int,
    period: int,
    budget: int,
    *,
    reserve_bits: Callable[[int], None],
) -> int | None:
    action = private_test_attribute(centered_carry_future, "_first_subgroup_even")
    assert callable(action)
    result: object = action(
        source,
        boundaries,
        width,
        stride,
        horizon,
        period,
        budget,
        reserve_bits=reserve_bits,
    )
    assert result is None or type(result) is int
    return result


def _first_packed_phase(
    source: int, cuts: int, mask: int, step3: int, step5: int, limit: int
) -> int | None:
    action = private_test_attribute(centered_carry_future, "_first_packed_phase")
    assert callable(action)
    result: object = action(source, cuts, mask, step3, step5, limit)
    assert result is None or type(result) is int
    return result


def test_bounded_joint_carry_interval_against_literal() -> None:
    rng = Random(453015)
    for _ in range(1500):
        raw = tuple(
            (
                1 << rng.randrange(1, 11),
                rng.randrange(-1023, 1024),
                rng.randrange(-1023, 1024),
            )
            for _ in range(rng.randrange(1, 6))
        )
        actions = tuple(CarryBit.affine(m, a, b) for m, a, b in raw)
        horizon = rng.randrange(0, 150)
        expected = next(
            (
                q
                for q in range(1, horizon + 1)
                if all((a + b * q) % m < m // 2 for m, a, b in raw)
            ),
            None,
        )
        assert (
            first_positive_zero(
                actions,
                max_states=4096,
                reserve_bits=lambda _: None,
                max_index=horizon,
            )
            == expected
        )
    for invalid in (-1, True):
        with pytest.raises(ValueError, match="first-hit bound"):
            first_positive_zero(
                (), max_states=1, reserve_bits=lambda _: None, max_index=invalid
            )


def test_bounded_joint_carry_closes_before_cartier_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER", "1")

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("closed interval opened a Cartier child or phase row")

    monkeypatch.setattr(CarryBit, "section", forbidden)
    monkeypatch.setattr(centered_carry_future, "_first_segmented_phase", forbidden)
    monkeypatch.setattr(centered_carry_future, "_first_packed_phase", forbidden)
    valuation = 3000
    source = (1 << valuation) - 1
    cuts = tuple(valuation + i for i in (*range(1, 8), 14))
    for horizon, expected in ((575, None), (576, 576), (2048, 576)):
        ledger = ResourceLedger()
        result = centered_carry_signal(
            source, cuts, horizon=horizon, ledger=ledger, max_phase_states=1
        )
        assert result.hits.homogeneous == expected
        assert ledger.entries == ledger.nodes == 0


def test_affine_first_hit_against_literal_period() -> None:
    rng = Random(15351130)
    for _ in range(1500):
        raw = [
            (
                1 << rng.randrange(1, 9),
                rng.randrange(-511, 512),
                rng.randrange(-511, 512),
            )
            for _ in range(rng.randrange(1, 6))
        ]
        actions = tuple(CarryBit.affine(m, a, b) for m, a, b in raw)
        period = max(m for m, _, _ in raw)
        expected = next(
            (
                q
                for q in range(1, period + 1)
                if all((a + b * q) % m < m // 2 for m, a, b in raw)
            ),
            None,
        )
        assert (
            first_positive_zero(actions, max_states=4096, reserve_bits=lambda _: None)
            == expected
        )


def test_live_carry_uses_guarded_affine_action(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER", "1")

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("the affine guard reopened a carry walk")

    monkeypatch.setattr(centered_carry_future, "_carry_segments", forbidden)
    v = 2048
    ledger = ResourceLedger()
    cuts = tuple(v + i for i in (1, 2, 3, 5))
    for horizon, expected in ((15, None), (16, 16), (64, 16)):
        got = centered_carry_signal((1 << v) - 1, cuts, horizon=horizon, ledger=ledger)
        assert (got.hits.homogeneous, got.hits.corrected) == (expected, None)
        assert ledger.nodes == ledger.entries == 0


def test_source_hermite_checks_admission_and_preserves_weight() -> None:
    v = 128
    source = (1 << v) - 1
    ledger = ResourceLedger()
    result = centered_carry_hermite(
        source,
        ((1, v + 6), (2, v + 6)),
        start=4,
        stride_log=4,
        levels=1,
        order=2,
        ledger=ledger,
    )
    assert result.selected == 0
    assert result.hermite == (comb(4, 2) + comb(20, 2)) % 8 == 4
    with pytest.raises(ValueError, match="exceeds certified future"):
        centered_carry_hermite(
            source,
            ((1, v + 6),),
            start=4,
            stride_log=4,
            levels=1000000,
            order=10**60,
            ledger=ledger,
        )
    assert ledger.nodes == ledger.entries == 0


def test_source_hermite_matches_weighted_literal_carries() -> None:
    rng = Random(1535)
    for _ in range(200):
        width = rng.randrange(2, 9)
        stride = max(2, (width + 1) // 2 - 2)
        levels = max(0, width - stride - 2) + rng.randrange(2)
        start = rng.randrange(2, 1 << stride)
        last = start + (((1 << levels) - 1) << stride)
        valuation = last + 2
        centered = (rng.getrandbits(width + 2) | 1) << valuation
        demands = tuple(
            (rng.randrange(8), valuation + rng.randrange(-1, width))
            for _ in range(rng.randrange(1, 5))
        )
        order = rng.randrange(last + 4)
        sigma = rng.choice((-1, 1))
        ledger = ResourceLedger()
        got = centered_carry_hermite(
            centered - 1,
            demands,
            start=start,
            stride_log=stride,
            levels=levels,
            order=order,
            sigma=sigma,
            ledger=ledger,
        )
        selected = weighted = 0
        for q in range(1 << levels):
            tick = start + (q << stride)
            bits: list[int] = []
            for port, cut in demands:
                modulus = 1 << cut
                low = centered % modulus
                if port >= 5:
                    bit = (
                        pow((3, 5, 15)[port - 5], tick, 2 * modulus)
                        * centered
                        // modulus
                    ) & 1
                elif port == 4:
                    first = pow(3, tick, modulus) * low % modulus
                    bit = (pow(5, tick, 2 * modulus) * first // modulus) & 1
                else:
                    gain = (3, 3, 5, 15)[port]
                    correction = (-(1 << tick)) % modulus if port == 0 else 0
                    bit = (
                        pow(gain, tick, 2 * modulus) * low + correction
                    ) // modulus & 1
                bits.append(bit)
            sign = (-1) ** sum(bits)
            weight = comb(tick, order)
            selected += sign * (weight & 1)
            weighted += (
                sign * weight * (-1 if sigma == -1 and (tick - order) & 1 else 1)
            )
        assert (got.selected, got.hermite) == (selected % 8, weighted % 8)
        assert ledger.nodes == ledger.entries == 0


def test_optional_cartier_refusal_preserves_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER", "1")

    def refuse(*_args: object, **_kwargs: object) -> None:
        raise BlockContextBudgetExceeded("optional quotient refused")

    from number_compiler.sequences.collatz.carry_boundary import coupled_carry_cartier

    monkeypatch.setattr(coupled_carry_cartier, "first_positive_zero", refuse)
    ledger = ResourceLedger()
    v = 2048
    cuts = tuple(v + i for i in (1, 2, 3, 5))
    signal = centered_carry_signal((1 << v) - 1, cuts, horizon=64, ledger=ledger)
    assert (signal.hits.homogeneous, signal.hits.corrected) == (16, None)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("packed", (False, True))
def test_cartier_refusal_reuses_only_the_exact_stride_phases(
    monkeypatch: pytest.MonkeyPatch, packed: bool
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.collatz.carry_boundary import coupled_carry_cartier

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER", "1")

    def unavailable_sparse_kernel(_limit: int) -> None:
        return None

    monkeypatch.setattr(
        centered_carry_future, "_sparse_kernel", unavailable_sparse_kernel
    )

    def refuse(*_args: object, **_kwargs: object) -> None:
        raise BlockContextBudgetExceeded("optional quotient refused")

    monkeypatch.setattr(coupled_carry_cartier, "first_positive_zero", refuse)
    calls: list[tuple[int, int, int]] = []

    def checked_power(base: int, exponent: int, modulus: int) -> int:
        calls.append((base, exponent, modulus))
        return pow(base, exponent, modulus)

    monkeypatch.setattr(dyadic_unit_phase, "pow", checked_power, raising=False)
    source, boundaries, width, stride, horizon = 53, [3, 7], 8, 4, 1024
    if not packed:
        monkeypatch.setattr(centered_carry_future, "_PACKED_CARRY_WORD_BITS", 7)
    expected = next(
        (
            tick
            for tick in range(stride, horizon + 1, stride)
            if all(
                ((base**tick * (source % (1 << cut))) >> cut) % 2 == 0
                for base in (3, 5, 15)
                for cut in boundaries
            )
        ),
        None,
    )
    result = _first_subgroup_even(
        source,
        boundaries,
        width,
        stride,
        horizon,
        1024,
        256,
        reserve_bits=lambda _: None,
    )
    assert result == expected
    assert calls == [(3, stride, 1 << width), (5, stride, 1 << width)]


def test_carry_sections_issue_only_requested_unit_phases() -> None:
    from unittest.mock import patch

    from number_compiler.sequences.collatz.carry_boundary import coupled_carry_cartier

    calls: list[tuple[int, int, int]] = []

    def checked_power(base: int, exponent: int, modulus: int) -> int:
        calls.append((base, exponent, modulus))
        return pow(base, exponent, modulus)

    with (
        patch.object(coupled_carry_cartier, "pow", checked_power, create=True),
        patch.object(dyadic_unit_phase, "pow", checked_power, create=True),
    ):
        coupled_carry_cartier.coupled_bits(9, ((1, 7),), 5, 2)
        assert calls == [(3, 5, 256), (3, 4, 256)]
        calls.clear()
        coupled_carry_cartier.coupled_bits(9, ((2, 7),), 5, 2)
        assert calls == [(5, 5, 256), (5, 4, 256)]
        calls.clear()
        coupled_carry_cartier.coupled_bits(9, ((3, 7),), 0, 2)
        assert calls == [(15, 4, 256)]
        calls.clear()
        coupled_carry_cartier.coupled_bits(9, ((3, 7),), 5, 2)
        assert calls == [(15, 5, 256), (15, 4, 256)]
        calls.clear()
        coupled_carry_cartier.coupled_bits(9, ((1, 7), (2, 7), (3, 7)), 5, 2)
        assert calls == [(3, 5, 256), (5, 5, 256), (3, 4, 256), (5, 4, 256)]

    foreign_stride = dyadic_unit_phase.DyadicCoupledStride(9, 2)
    with pytest.raises(ValueError, match="another ring or exponent"):
        coupled_carry_cartier.coupled_bits(9, ((3, 7),), 0, 2, stride=foreign_stride)
    foreign_stride = dyadic_unit_phase.DyadicCoupledStride(8, 3)
    with pytest.raises(ValueError, match="another ring or exponent"):
        coupled_carry_cartier.coupled_bits(9, ((3, 7),), 0, 2, stride=foreign_stride)
    unit_stride = dyadic_unit_phase.DyadicCoupledStride(2, 0)
    assert (unit_stride.multiplier(3), unit_stride.multiplier(5)) == (3, 1)


def test_native_sparse_fallback_receives_the_same_bounded_stride_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.collatz.carry_boundary import coupled_carry_cartier

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER", "1")

    def refuse(*_args: object, **_kwargs: object) -> None:
        raise BlockContextBudgetExceeded("optional quotient refused")

    monkeypatch.setattr(coupled_carry_cartier, "first_positive_zero", refuse)
    observed: list[tuple[int, int, int, int, int]] = []

    def native(
        source: int, cuts: int, step3: int, step5: int, limit: int
    ) -> int | None:
        observed.append((source, cuts, step3, step5, limit))
        assert all(0 <= value < 1 << 32 for value in (source, cuts, step3, step5))
        return _first_packed_phase(source, cuts, 255, step3, step5, limit)

    def checked_sparse_kernel(
        _limit: int,
    ) -> Callable[[int, int, int, int, int], int | None]:
        return native

    monkeypatch.setattr(centered_carry_future, "_sparse_kernel", checked_sparse_kernel)
    result = _first_subgroup_even(
        53, [3, 7], 8, 4, 4096, 4096, 1024, reserve_bits=lambda _: None
    )
    expected = next(
        tick
        for tick in range(4, 4097, 4)
        if all(
            ((base**tick * 53 >> cut) - (53 >> cut)) % 2 == 0
            for base in (3, 5, 15)
            for cut in (3, 7)
        )
    )
    assert result == expected
    assert observed == [(53, (1 << 3) | (1 << 7), 81, 113, 1024)]

    with pytest.raises(ValueError, match="positive power of two"):
        _first_subgroup_even(
            53, [3, 7], 8, 6, 4096, 4096, 1024, reserve_bits=lambda _: None
        )

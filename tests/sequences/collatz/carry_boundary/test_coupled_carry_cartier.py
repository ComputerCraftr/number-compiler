"""Independent controls for coupled affine carry observations."""

from math import comb
from random import Random

import pytest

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
            bits = []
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

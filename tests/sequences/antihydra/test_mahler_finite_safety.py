"""Source-bound finite safety agrees with independent rational iteration."""

from __future__ import annotations

from fractions import Fraction
from random import Random
from typing import NoReturn

import pytest

from number_compiler.sequences.antihydra import mahler_finite_safety as safety_owner
from number_compiler.sequences.antihydra.mahler_finite_safety import (
    certify_finite_safety,
    finite_safety,
)
from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
    MahlerFixedOddHarmonicRing,
)
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.runtime import (
    AntihydraArithmeticTerm,
    ArithmeticResult,
)


def _literal(
    source: int, tail: Fraction, horizon: int
) -> tuple[int | None, int, Fraction]:
    if not 0 <= tail < Fraction(1, 2):
        return 0, source, tail
    for tick in range(1, horizon + 1):
        parity = source & 1
        following = (3 * tail - parity) / 2
        if not 0 <= following < Fraction(1, 2):
            return tick, source, tail
        source = (3 * source + parity) // 2
        tail = following
    return None, source, tail


def test_source_seven_and_initial_guard() -> None:
    term = AntihydraArithmeticTerm(0, shared_cache=False)
    result = term.result()
    action = MahlerJointFutureAction.from_source_prefix(7, 2)
    assert action.innovation == 5
    assert action.endpoint(7) == 17
    assert action.guard.empty
    assert finite_safety(result, Fraction(1, 3), 4)["first_unsafe_tick"] == 2
    assert finite_safety(result, Fraction(1, 2), 0)["first_unsafe_tick"] == 0
    assert finite_safety(result, Fraction(1, 3), 0)["completed_ticks"] == 0


def test_integer_carry_return_cannot_authorize_an_empty_fractional_guard() -> None:
    source = 7
    for _ in range(606):
        source = (3 * source + (source & 1)) // 2
    action = MahlerJointFutureAction.from_source_prefix(source, 6)
    # The 18-bit source strip is periodic with period three. Even an
    # unknown incoming carry in the full 0..728 interval cannot change
    # its upper six returned bits after the six-tick moving-cut action.
    strip = (source >> 117) & ((1 << 18) - 1)
    assert strip not in (0, (1 << 18) - 1)
    assert all((strip >> bit) & 1 == (strip >> (bit + 3)) & 1 for bit in range(15))
    lower = (3**6 * strip) >> 12
    upper = (3**6 * strip + 3**6 - 1) >> 12
    assert lower == upper
    assert lower % 64 == strip >> 12
    physical = source
    for _ in range(6):
        physical = (3 * physical + (physical & 1)) // 2
    assert action.endpoint(source) == physical
    assert (physical >> (117 - 6 + 12)) & 63 == strip >> 12

    assert action.innovation == 503
    assert Fraction(action.innovation, action.gain) == Fraction(503, 729)
    assert Fraction(503, 729) > Fraction(1, 2)
    assert action.guard.empty

    for tail in (Fraction(1, 3), Fraction(2, 5), Fraction(49, 100)):
        failure, endpoint, fraction = _literal(source, tail, 6)
        packet = certify_finite_safety(source, tail, 6, reserve_bits=lambda _: None)
        assert failure is not None
        assert packet["first_unsafe_tick"] == failure
        assert packet["integer_endpoint"] == endpoint
        assert packet["fractional_endpoint"] == str(fraction)


def test_centered_and_signed_physical_moving_cuts() -> None:
    rng = Random(519)
    for _ in range(1000):
        width = rng.randrange(6, 30)
        ticks = rng.randrange(1, 7)
        source = rng.randrange(1 << (width + 8))
        upper, lower = divmod(source, 1 << width)
        centered, lower_centered = source, lower
        physical, lower_physical = source, lower
        for _ in range(ticks):
            centered = (3 * centered + (centered & 1)) // 2
            lower_centered = (3 * lower_centered + (lower_centered & 1)) // 2
            physical = 3 * physical // 2
            lower_physical = 3 * lower_physical // 2

        centered_carry = lower_centered >> (width - ticks)
        assert 0 <= centered_carry < 3**ticks
        assert centered >> (width - ticks) == 3**ticks * upper + centered_carry
        correction = 3**ticks * lower - (1 << ticks) * lower_physical
        signed = (15**ticks * lower - 5**ticks * correction) >> width
        assert 0 <= signed < 15**ticks
        assert signed == (5**ticks * lower_physical) >> (width - ticks)
        assert 10**ticks * physical == 15**ticks * source - 5**ticks * (
            3**ticks * source - (1 << ticks) * physical
        )


def test_physical_floor_correction_changes_the_recentered_decimal_cut() -> None:
    centered = 7
    for _ in range(8):
        centered = (3 * centered + (centered & 1)) // 2
    physical = centered + 1
    endpoint = physical
    for _ in range(6):
        endpoint = 3 * endpoint // 2
    correction = 3**6 * physical - 2**6 * endpoint
    assert correction == 314
    assert (3**6 * physical // 2**6 // 10) % 100 == 30
    assert (endpoint // 10) % 100 == 29


def test_exact_rational_sources_against_literal() -> None:
    rng = Random(74601)
    for _ in range(1200):
        source = rng.randrange(1, 1 << 24)
        denominator = rng.randrange(1, 200)
        tail = Fraction(rng.randrange(denominator), denominator)
        horizon = rng.randrange(0, 130)
        expected_failure, expected_source, expected_tail = _literal(
            source, tail, horizon
        )
        packet = certify_finite_safety(
            source, tail, horizon, reserve_bits=lambda _: None
        )
        assert packet["first_unsafe_tick"] == expected_failure
        assert packet["integer_endpoint"] == expected_source
        assert packet["fractional_endpoint"] == str(expected_tail)
        assert packet["completed_ticks"] == (
            horizon if expected_failure is None else max(0, expected_failure - 1)
        )


def test_certified_run_uses_no_source_prefix_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("replayed a source prefix")

    monkeypatch.setattr(MahlerJointFutureAction, "from_source_prefix", forbidden)
    packet = certify_finite_safety(
        1 << 300, Fraction(0), 256, reserve_bits=lambda _: None
    )
    assert packet["disposition"] == "safe-prefix"
    assert packet["integer_endpoint"] == 3**256 * (1 << 44)


def test_authenticated_repeated_odd_run_powers_before_discovery(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source, modulus = MahlerFixedOddHarmonicRing.source_cylinder(3, 80)
    source = source or modulus
    count = 0
    work: dict[str, int] = {}
    original = MahlerJointFutureAction.then

    def counted(
        first: MahlerJointFutureAction, following: MahlerJointFutureAction
    ) -> MahlerJointFutureAction:
        nonlocal count
        count += 1
        return original(first, following)

    monkeypatch.setattr(MahlerJointFutureAction, "then", counted)

    def forbid_prefix(*_args: object, **_kwargs: object) -> NoReturn:
        pytest.fail("replayed source parity")

    def forbid_unjoined(*_args: object, **_kwargs: object) -> NoReturn:
        pytest.fail("verified return used the unjoined dispatcher")

    monkeypatch.setattr(MahlerJointFutureAction, "from_source_prefix", forbid_prefix)
    monkeypatch.setattr(MahlerJointFutureAction, "apply", forbid_unjoined)
    expected_failure, endpoint, tail = _literal(source, Fraction(9, 19), 240)
    packet = certify_finite_safety(
        source,
        Fraction(9, 19),
        240,
        reserve_bits=lambda _: None,
        count=work.__setitem__,
    )
    assert expected_failure is None
    assert packet["disposition"] == "safe-prefix"
    assert packet["integer_endpoint"] == endpoint
    assert packet["fractional_endpoint"] == str(tail)
    assert work == {
        "mahler_finite_prime_seam_checks": 1,
        "mahler_finite_verified_macro_applications": 1,
        "mahler_finite_verified_macro_ticks": 240,
    }
    assert count < 40


def test_live_receiving_odd_boundary_is_half_open() -> None:
    result = AntihydraArithmeticTerm(2, shared_cache=False).result()
    lower = Fraction(13, 27)
    joined = finite_safety(result, lower, 2)
    assert joined["integer_endpoint"] == 39
    assert joined["fractional_endpoint"] == "1/3"
    assert joined["first_unsafe_tick"] is None

    below = lower - Fraction(1, 10_000)
    finite = finite_safety(result, below, 2)
    assert finite["integer_endpoint"] == joined["integer_endpoint"]
    assert finite["first_unsafe_tick"] is None
    first_failure = finite_safety(result, below, 3)
    assert first_failure["first_unsafe_tick"] == 3
    assert first_failure["completed_ticks"] == 2


@pytest.mark.parametrize("mutation", ["clock", "receiving-port", "source"])
def test_joined_return_refuses_before_endpoint(
    mutation: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    term = AntihydraArithmeticTerm(2, shared_cache=False)
    result = term.result()

    def forbidden(_action: MahlerJointFutureAction, _source: int) -> int:
        pytest.fail("a refused macro reached endpoint execution")

    monkeypatch.setattr(MahlerJointFutureAction, "endpoint", forbidden)
    if mutation == "clock":

        def wrong_clock(*_args: object, **_kwargs: object) -> int:
            return 3

        monkeypatch.setattr(safety_owner, "odd_return_clock", wrong_clock)
    elif mutation == "receiving-port":
        original = MahlerFixedOddHarmonicRing.odd_modulus_residue

        def changed(ring: MahlerFixedOddHarmonicRing, modulus: int, copies: int) -> int:
            return (original(ring, modulus, copies) + 1) % modulus

        monkeypatch.setattr(MahlerFixedOddHarmonicRing, "odd_modulus_residue", changed)
    else:
        original_factory = MahlerFixedOddHarmonicRing.from_source

        def changed_source(source: int) -> MahlerFixedOddHarmonicRing:
            return original_factory(source + 8)

        monkeypatch.setattr(MahlerFixedOddHarmonicRing, "from_source", changed_source)
    with pytest.raises(ValueError, match="disagree|lost its source"):
        finite_safety(result, Fraction(53, 108), 2)


def test_reservation_and_source_validation() -> None:
    term = AntihydraArithmeticTerm(0, shared_cache=False)
    result = term.result()

    def refuse(_bits: int) -> None:
        raise MemoryError("scratch refused")

    with pytest.raises(MemoryError, match="scratch refused"):
        certify_finite_safety(7, Fraction(1, 3), 1, reserve_bits=refuse)
    with pytest.raises(ValueError, match="unbound"):
        finite_safety(object.__new__(ArithmeticResult), Fraction(1, 3), 1)
    with pytest.raises(ValueError, match="horizon"):
        finite_safety(result, Fraction(0), 4097)


def test_two_odd_steps_refuse_before_ring(monkeypatch: pytest.MonkeyPatch) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("unnecessary harmonic acquisition")

    monkeypatch.setattr(MahlerFixedOddHarmonicRing, "from_source", forbidden)
    for source in (3, 7, 11, 15, 103):
        for tail in (Fraction(1, 3), Fraction(2, 5), Fraction(499, 1000)):
            packet = certify_finite_safety(
                source, tail, 12, reserve_bits=lambda _: None
            )
            assert packet["first_unsafe_tick"] == 2
            assert packet["completed_ticks"] == 1
            assert packet["integer_endpoint"] == (3 * source + 1) // 2
            assert packet["fractional_endpoint"] == str((3 * tail - 1) / 2)


def test_two_odd_boundary_refusal_occurs_at_first_step() -> None:
    packet = certify_finite_safety(
        7, Fraction(333, 1000), 10, reserve_bits=lambda _: None
    )
    assert packet["first_unsafe_tick"] == 1
    assert packet["completed_ticks"] == 0

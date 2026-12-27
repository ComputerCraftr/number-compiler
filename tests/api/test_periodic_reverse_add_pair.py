"""Two ordered carry faces stay bound to the original periodic source."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler import kernels
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.sequences.double_reverse import rational
from number_compiler.sequences.reverse_add.periodic_pair import (
    checked_two_tick_periodic_band,
)
from number_compiler.sequences.reverse_add.periodic_window import (
    WindowDecline,
    periodic_reverse_add_window,
)
from tests.support.backward_radix import (
    altered_proposal,
    proposal,
    trace_proposal_widths,
)


@pytest.mark.parametrize(
    ("start", "expected", "first", "visits"),
    (
        (1, (7, 0, 8, 3, 1, 4, 5, 8), 0, 24),
        (2**40 + 17, (9, 5, 5, 4, 4, 0, 4, 6), 2**40 + 8, 32),
    ),
)
def test_two_faces_use_one_bounded_source_band(
    start: int,
    expected: tuple[int, ...],
    first: int,
    visits: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[tuple[int, int]] = []
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", raising=False)
    endpoint = compiler.nth_rational_reverse_add(
        Fraction(1, 983), 2, max_state_bits=8192
    )
    assert rational.rational_window(endpoint, 10, start, 8) == expected

    def action(
        a: int, q: int, radix: int, offset: int, count: int
    ) -> tuple[object, ...]:
        calls.append((offset, count))
        return proposal(a, q, radix, offset, count)

    def forbidden(*args: int) -> tuple[int, int]:
        raise AssertionError("a chronological period was scanned")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    monkeypatch.setattr(rational, "_next", forbidden)
    assert (
        compiler.rational_reverse_band(
            Fraction(1, 983), 2, start, 8, FamilyId.REVERSE_ADD, max_state_bits=8192
        )
        == expected
    )
    assert calls == [(first, visits)]


def test_two_faces_refuse_improper_sum_and_unfunded_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        pytest.fail("refused pair loaded the native backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "reverse_quotients_module", forbidden)
    # A decisive first carry proves the first endpoint is not proper.
    assert checked_two_tick_periodic_band(Fraction(6, 7), 10, 2**40, 8, 4096) is None
    assert checked_two_tick_periodic_band(Fraction(1, 983), 10, 1, 8, 4096) is None
    assert checked_two_tick_periodic_band(Fraction(1, 983), 10, 1, 4096, 8192) is None


@pytest.mark.parametrize(
    ("source", "start", "count", "visits"),
    (
        (Fraction(1, 11), 1, 1, 1),
        (Fraction(1, 11), 1, 10, 1),
        (Fraction(1, 11), 2**40 + 17, 8, 1),
        (Fraction(203, 15873), 1, 6, 6),
        (Fraction(203, 15873), 2**40 + 17, 6, 6),
    ),
)
def test_neutral_first_endpoint_is_checked_and_returns_zero_band(
    source: Fraction,
    start: int,
    count: int,
    visits: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*args: object, **kwargs: object) -> int:
        raise AssertionError(
            "neutral source scanned a period or entered the integer owner"
        )

    calls = trace_proposal_widths(monkeypatch)
    monkeypatch.setattr(rational, "_next", forbidden)
    monkeypatch.setattr(NumberCompiler, "nth", forbidden)
    assert (
        NumberCompiler(shared_cache=False).rational_reverse_band(
            source, 2, start, count, FamilyId.REVERSE_ADD, max_state_bits=4096
        )
        == (0,) * count
    )
    assert calls == [visits]


def test_neutral_partial_orbit_declines_and_tight_cap_falls_back(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls = trace_proposal_widths(monkeypatch)
    assert (
        checked_two_tick_periodic_band(Fraction(203, 15873), 10, 1, 3, 200_000) is None
    )
    assert calls == [9]
    calls.clear()
    assert NumberCompiler(shared_cache=False).rational_reverse_band(
        Fraction(1, 11), 2, 1, 1, FamilyId.REVERSE_ADD, max_state_bits=8
    ) == (0,)
    assert calls == [2]


def test_far_neutral_prefix_is_checked_before_second_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[tuple[int, int]] = []
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", raising=False)
    endpoint = compiler.nth_rational_reverse_add(
        Fraction(6, 19), 2, max_state_bits=8192
    )
    assert rational.rational_window(endpoint, 10, 2**40 + 17, 8) == (
        6,
        0,
        8,
        9,
        8,
        7,
        1,
        6,
    )

    def action(
        a: int, q: int, radix: int, offset: int, count: int
    ) -> tuple[object, ...]:
        calls.append((offset, count))
        return proposal(a, q, radix, offset, count)

    def forbidden(*args: int) -> tuple[int, int]:
        raise AssertionError("a chronological period was scanned")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    monkeypatch.setattr(rational, "_next", forbidden)
    assert compiler.rational_reverse_band(
        Fraction(6, 19), 2, 2**40 + 17, 8, FamilyId.REVERSE_ADD, max_state_bits=8192
    ) == (6, 0, 8, 9, 8, 7, 1, 6)
    assert calls == [(0, 8), (2**40 + 8, 32)]


def test_two_faces_reject_changed_source_packet(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=altered_proposal),
    )
    with pytest.raises(ValueError, match="backward radix"):
        checked_two_tick_periodic_band(Fraction(1, 983), 10, 1, 8, 8192)


def test_checked_nonminimal_period_closes_neutral_carry(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    assert periodic_reverse_add_window(Fraction(1, 11), 10, 1, 2, 4096) == (0, 0)
    assert periodic_reverse_add_window(Fraction(1, 11), 10, 1, 6, 4096) == (0,) * 6
    six = Fraction(203, 15873)
    assert (
        periodic_reverse_add_window(six, 10, 1, 3, 100_000) is WindowDecline.UNRESOLVED
    )
    assert periodic_reverse_add_window(six, 10, 1, 6, 4096) == (0,) * 6
    # A zero or one delayed by neutral columns must be respected.
    assert periodic_reverse_add_window(Fraction(11789, 999999), 10, 1, 6, 4096) == (
        9,
        9,
        8,
        8,
        9,
        9,
    )
    assert periodic_reverse_add_window(Fraction(13789, 999999), 10, 1, 6, 4096) == (
        0,
        0,
        1,
        1,
        0,
        0,
    )
    assert checked_two_tick_periodic_band(Fraction(11789, 999999), 10, 1, 6, 4096) == (
        9,
        9,
        7,
        7,
        9,
        9,
    )
    assert (
        checked_two_tick_periodic_band(Fraction(13789, 999999), 10, 1, 6, 4096) is None
    )

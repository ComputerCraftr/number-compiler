"""Independent orbit and finite exterior controls for reflected boundaries."""

from __future__ import annotations

import random
import sys
from pathlib import Path

import pytest

from devtools.experiments.double_reverse.reflected_boundary_closure import (
    candidate_reflected_period,
    close_reflected_boundary,
)
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture
from tests.support.installed_wheel_fixture import run_installed_wheel_fixture

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ["native", "pure"])
def test_developer_closure_reads_one_installed_source(mode: str) -> None:
    assert mode in ("native", "pure")
    run_installed_wheel_fixture(
        Path(__file__).with_name("reflected_boundary_source_fixture.py"),
        "native" if mode == "native" else "pure",
    )


def literal_snapshots(seed: int, ticks: set[int]) -> dict[int, str]:
    """Acquire complete physical terms with decimal string arithmetic."""
    old_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        value = seed
        snapshots: dict[int, str] = {}
        for tick in range(max(ticks) + 1):
            text = str(value)
            if tick in ticks:
                snapshots[tick] = text
            if tick < max(ticks):
                value = 2 * int(text[::-1])
        return snapshots
    finally:
        sys.set_int_max_str_digits(old_limit)


def low_digits(word: str, width: int) -> bytes:
    return bytes(int(digit) for digit in reversed(word[-width:]))


def test_two_tick_transfer_matches_independent_literal_cells() -> None:
    rng = random.Random(519)
    for _ in range(500):
        width = rng.randrange(6, 48)
        digits = bytes(
            [rng.randrange(1, 10)] + [rng.randrange(10) for _ in range(width)]
        )
        quiet = int(digits[0] < 5)
        first = [int(digits[0] >= 5)] + [
            2 * digits[i - 1] % 10 + int(digits[i] >= 5) for i in range(1, len(digits))
        ]
        expected = bytes(
            2 * first[i + quiet] % 10 + int(first[i + quiet - 1] >= 5)
            if i + quiet
            else 2 * first[0] % 10
            for i in range(width - 3)
        )
        assert two_tick_aperture(digits, quiet, width - 3) == expected


@pytest.mark.parametrize(
    (
        "seed",
        "period",
        "deep_start",
        "deep_context",
        "shallow_start",
        "shallow_context",
    ),
    [
        pytest.param(1, 1728, 9956, 434, 7770, 331, marks=pytest.mark.exhaustive),
        pytest.param(168, 1728, 9200, 423, 6937, 331, marks=pytest.mark.exhaustive),
        pytest.param(
            196,
            2304,
            19388,
            436,
            7674,
            332,
            marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive),
        ),
        pytest.param(
            73,
            1152,
            11241,
            430,
            8087,
            334,
            marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive),
        ),
    ],
)
def test_all_exterior_closure_on_actual_source_boundaries(
    seed: int,
    period: int,
    deep_start: int,
    deep_context: int,
    shallow_start: int,
    shallow_context: int,
) -> None:
    ticks = {
        deep_start,
        deep_start + 1,
        deep_start + period,
        deep_start + period + 1,
        shallow_start,
        shallow_start + 1,
        shallow_start + period,
        shallow_start + period + 1,
    }
    if seed == 1:
        ticks.update((9729, 9730, 9731, 11457, 11459, 9967, 11695))
    rows = literal_snapshots(seed, ticks)
    for start, context, width in (
        (deep_start, deep_context, 415),
        (shallow_start, shallow_context, 322),
    ):
        first = low_digits(rows[start], context)
        second = low_digits(rows[start + 1], context)
        assert (
            candidate_reflected_period(
                first, second, max_states=100000, max_period=period
            )
            == period
        )
        certificate = close_reflected_boundary(
            first,
            second,
            width=width,
            period=period,
            max_states=100000,
            max_edges=1000000,
        )
        assert certificate.checked_edges == len(certificate.states) * 10
        assert sum(certificate.physical_growth) == period // 2
        assert certificate.physical_growth[0] == len(rows[start + 1]) - len(rows[start])
        for phase in (0, 1):
            assert certificate.ends(phase) == (
                rows[start + phase][:width],
                rows[start + phase][-width:],
            )
            assert certificate.ends(phase) == (
                rows[start + period + phase][:width],
                rows[start + period + phase][-width:],
            )
            assert (
                phase,
                low_digits(rows[start + period + phase], context),
            ) in certificate.states
        observed = tuple(certificate.ends(phase) for phase in range(period))
        for divisor in range(1, period):
            if period % divisor == 0:
                assert any(
                    observed[phase] != observed[(phase + divisor) % period]
                    for phase in range(period)
                )
        if seed == 1 and width == 415:
            early, late = rows[9967], rows[11695]
            assert len(late) - len(early) == 864
            assert (early[:415], early[-415:]) == (late[:415], late[-415:])
            assert early[-418:] == late[-418:] and early[-419:] != late[-419:]
            phase = (9967 - start) % period
            assert (phase, low_digits(early, context)) in certificate.states
            assert (phase, low_digits(late, context)) in certificate.states
            assert certificate.ends(phase) == (early[:415], early[-415:])
            earlier_first, earlier_second = rows[9729], rows[11457]
            assert (earlier_first[:415], earlier_first[-415:]) == (
                earlier_second[:415],
                earlier_second[-415:],
            )
            assert earlier_first[-416] == "1" and earlier_second[-416] == "9"
            assert rows[9731][-415] == "6" and rows[11459][-415] == "8"
            assert (9729 - start) % period == (11457 - start) % period
            with pytest.raises(ValueError, match="splits at a returning phase"):
                close_reflected_boundary(
                    low_digits(rows[9729], context),
                    low_digits(rows[9730], context),
                    width=width,
                    period=period,
                    max_states=20000,
                    max_edges=200000,
                )
            assert (phase, low_digits(early, context)) != (
                phase,
                low_digits(late, context),
            )


def test_graph_budget_and_mutated_roots_refuse() -> None:
    words = literal_snapshots(1, {240, 241})
    first, second = (low_digits(words[tick], 21) for tick in (240, 241))
    with pytest.raises(ValueError, match="lasso state budget"):
        candidate_reflected_period(first, second, max_states=1, max_period=48)
    with pytest.raises(ValueError, match="candidate period budget"):
        candidate_reflected_period(first, second, max_states=10000, max_period=1)
    with pytest.raises(ValueError, match="state budget"):
        close_reflected_boundary(
            first, second, width=16, period=48, max_states=2, max_edges=10000
        )
    with pytest.raises(ValueError, match="edge budget"):
        close_reflected_boundary(
            first, second, width=16, period=48, max_states=10000, max_edges=1
        )
    with pytest.raises(ValueError, match="phase guard"):
        close_reflected_boundary(
            bytes([0]) + first[1:],
            second,
            width=16,
            period=48,
            max_states=10000,
            max_edges=100000,
        )

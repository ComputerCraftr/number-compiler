"""Physical controls for the source-issued uniform interior action."""

from __future__ import annotations

import sys
from decimal import Decimal
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _source(high: str, digit: str, length: int, low: str) -> int:
    return int(Decimal(high + digit * length + low))


def _literal(value: int, steps: int) -> int:
    for _ in range(steps):
        value = 5 * int(Decimal(format(Decimal(value), "f")[::-1]))
    return value


@pytest.fixture(autouse=True)
def _low_decimal_limit() -> object:
    prior = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(640)
    try:
        yield
    finally:
        sys.set_int_max_str_digits(prior)


@pytest.mark.parametrize("steps", (1, 2, 3, 8, 32, 63))
def test_uniform_band_transports_two_fringe_seams_and_normalization(steps: int) -> None:
    rng = Random(5800 + steps)
    for _ in range(10):
        high = str(rng.randrange(1, 10)) + f"{rng.randrange(100):02}"
        low = f"{rng.randrange(1000):03}"
        digit = str(rng.randrange(1, 10))
        seed = _source(high, digit, 800, low)
        expected = _literal(seed, steps)
        with FiveReverseTerm(seed, steps, max_steps=steps, max_state_bits=4096) as term:
            with (
                patch.object(
                    FiveReverseTerm,
                    "packed_value",
                    side_effect=AssertionError("packed row"),
                ),
                patch.object(
                    FiveReverseTerm, "_next", side_effect=AssertionError("physical row")
                ),
            ):
                assert term.materialize(max_bits=4096) == expected
            counters = term.resource_ledger.counters
            assert counters["five_reverse_uniform_band_actions"] == 1
            assert counters["five_reverse_uniform_band_symbols"] >= 800 - steps
            assert counters["five_reverse_uniform_represented_ticks"] == steps
            assert counters["five_reverse_uniform_fringe_digit_reads"] > 0
            assert counters.get("native_diagonal_tiles", 0) == 0
            assert counters.get("five_reverse_portable_attempted_ticks", 0) == 0


def test_same_source_core_supports_distinct_contexts_and_successor() -> None:
    for high, low in (("2", "8"), ("91", "100"), ("540", "1")):
        source = _source(high, "6", 800, low)
        with FiveReverseTerm(source, 32, max_steps=33, max_state_bits=4096) as first:
            target = first.materialize(max_bits=4096)
            assert (
                first.resource_ledger.counters["five_reverse_uniform_band_symbols"]
                >= 768
            )
        with FiveReverseTerm(target, 8, max_steps=8, max_state_bits=4096) as second:
            assert second.materialize(max_bits=4096) == _literal(source, 40)
            assert (
                second.resource_ledger.counters["five_reverse_uniform_band_actions"]
                == 1
            )


@pytest.mark.parametrize("digit", "123456789")
def test_full_uniform_source_preserves_physical_edges(digit: str) -> None:
    source = _source("", digit, 800, "")
    expected = _literal(source, 32)
    with FiveReverseTerm(source, 32, max_steps=32, max_state_bits=4096) as term:
        assert term.materialize(max_bits=4096) == expected
        assert term.resource_ledger.counters["five_reverse_uniform_band_actions"] == 1


def test_invalid_source_and_budget_use_the_exact_fallback() -> None:
    source_text = "2" + "6" * 380 + "3" + "6" * 419 + "8"
    source = int(Decimal(source_text))
    expected = _literal(source, 2)
    with FiveReverseTerm(source, 2, max_steps=2, max_state_bits=4096) as term:
        assert term.materialize(max_bits=4096) == expected
        assert "five_reverse_uniform_band_actions" not in term.resource_ledger.counters
    source = _source("1", "6", 800, "0")
    expected = _literal(source, 2)
    with FiveReverseTerm(
        source, 2, max_steps=2, max_state_bits=source.bit_length() + 10
    ) as term:
        assert term.materialize(max_bits=4096) == expected
        assert "five_reverse_uniform_band_actions" not in term.resource_ledger.counters


def test_mutated_source_fails_before_the_band_action() -> None:
    source = _source("2", "6", 800, "8")
    with FiveReverseTerm(source, 2, max_steps=2, max_state_bits=4096) as term:
        term.seed += 1
        with pytest.raises(ValueError, match="binding"):
            term.materialize(max_bits=4096)

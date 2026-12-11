"""Exact controls for opt-in bounded rotor contractions."""

from __future__ import annotations

from collections.abc import Callable
from random import Random
from typing import Never, cast

import pytest

from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_cf_rational_rotor as rotor
from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal
from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import SettledPow5Inlet
from tests.support.private_attributes import private_test_attribute


def forbidden(*_args: object, **_kwargs: object) -> Never:
    raise AssertionError("admitted rotor opened an old source row")


def _literal(
    exponent: int, cut: int, width: int, rows: int, modulus: int
) -> tuple[tuple[int, int], tuple[int, int]]:
    a, b, c, d = 1, 0, 0, 1
    for row in range(rows):
        value = pow(5, exponent + row) % 10**cut // 10 ** (cut - width)
        for letter in f"{value:0{width}d}":
            coefficient = int(letter) + 1
            a, b, c, d = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
    return ((a, b), (c, d))


def test_opt_in_whole_band_dispatch_and_refusal(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_ROTOR", "1")
    monkeypatch.setattr(temporal, "_fold_rows", forbidden)
    for args, budget in (
        ((14, 11, 10, 1024, 25), 2560),
        ((11, 8, 8, 48, 25), 256),  # a partial period, not two full periods
        ((103, 10, 1, 4, 5), 2),
    ):
        ledger = ResourceLedger()
        refused = temporal.temporal_band(
            *args, ledger=ledger, max_observer_terms=budget - 1
        )
        assert refused["status"] == "unavailable"
        assert refused["work"] == {
            "rows": 0,
            "digits": 0,
            "digit_folds": 0,
            "matrix_joins": 0,
        }
        packet = temporal.temporal_band(*args, ledger=ledger, max_observer_terms=budget)
        assert packet["status"] == "available"
        assert packet["matrix"] == _literal(*args)
        assert ledger.counters["mahler_cf_temporal_opened_digits"] == budget
        assert ledger.nodes == ledger.entries == 0


def test_explicit_rotor_budget_uses_protected_prefix_before_suffix(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_ROTOR", "1")
    monkeypatch.setattr(rotor, "_zip_rows", forbidden)
    cut, exponent, rows, width = 8, 9, 289, 8
    phase = 5 ** (rows - 2)
    request = (phase, 8 * phase + 1, 3, 1, rows)
    expected = _literal(exponent, cut, width, rows, 25)
    original = cast(
        Callable[[int, int, int, int, int, int], tuple[MatrixEntries, MatrixEntries]],
        private_test_attribute(temporal, "_fold_rows"),
    )
    suffixes: list[int] = []

    def checked(
        start: int, cut: int, width: int, modulus: int, rows: int, prefix_rows: int
    ) -> tuple[tuple[int, int, int, int], tuple[int, int, int, int]]:
        assert start == exponent + 288 and rows == 1
        suffixes.append(rows)
        return original(start, cut, width, modulus, rows, prefix_rows)

    monkeypatch.setattr(temporal, "_fold_rows", checked)
    for budget, accepted in ((263, False), (264, True)):
        ledger = ResourceLedger()
        packet = temporal.temporal_band(
            exponent,
            cut,
            width,
            rows,
            25,
            ledger=ledger,
            max_observer_terms=budget,
            rotor=request,
        )
        assert (packet["status"] == "available") == accepted
        if accepted:
            assert packet["matrix"] == expected
            assert ledger.counters["mahler_cf_temporal_opened_digits"] == 264
        else:
            assert suffixes == []
        assert ledger.nodes == ledger.entries == 0
    assert suffixes == [1]


def test_whole_band_rotor_first_exit_random_sources() -> None:
    rng = Random(42412)
    found = 0
    for _ in range(2500):
        cut = rng.randrange(4, 19)
        width = rng.choice((1, 2, 3, cut))
        exponent = cut + rng.randrange(5000)
        rows = rng.randrange(3, 50)
        reference = rotor.select_whole_band_rotor(
            SettledPow5Inlet(exponent, cut), width, rows
        )
        if reference is None:
            continue
        found += 1
        phase = reference.numerator
        for tick in range(reference.matched_rows + (reference.matched_rows < rows)):
            value = pow(5, exponent + tick, int(10**cut)) // int(10 ** (cut - width))
            expected = 10**width * phase // reference.denominator
            assert (value == expected) == (tick < reference.matched_rows)
            phase = 5 * phase % reference.denominator
        for modulus in (5, 25):
            product, _ = rotor.fold_whole_band_rotor(reference, modulus)
            assert product == tuple(
                sum(_literal(exponent, cut, width, reference.matched_rows, modulus), ())
            )
    assert found > 20

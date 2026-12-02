"""Literal controls for the fixed-width modular temporal CF source."""

from __future__ import annotations

import random
from typing import cast

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal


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


def test_fixed_cut_temporal_matches_literal_and_releases_scratch() -> None:
    rng = random.Random(3918)
    for modulus in (5, 25):
        for _ in range(80):
            cut = rng.randrange(4, 19)
            width = rng.randrange(1, cut + 1)
            exponent = rng.randrange(cut, cut + 20)
            rows = rng.randrange(0, 40)
            ledger = ResourceLedger()
            packet = temporal.temporal_band(
                exponent,
                cut,
                width,
                rows,
                modulus,
                ledger=ledger,
                max_observer_terms=4096,
            )
            assert packet["status"] == "available"
            assert packet["matrix"] == _literal(exponent, cut, width, rows, modulus)
            assert ledger.nodes == 0


@pytest.mark.parametrize("cut,width", ((8, 1), (8, 8), (9, 4), (10, 10)))
def test_mod25_half_period_transports_both_signed_leading_flips(
    cut: int, width: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    exponent = cut + 3
    period = 1 << (cut - 2)
    half = period // 2
    rows = 3 * period + half + 1
    expected = _literal(exponent, cut, width, rows, 25)
    source = [pow(5, exponent + offset, 10**cut) for offset in range(half)]
    assert any(value // 10 ** (cut - 1) < 5 for value in source)
    assert any(value // 10 ** (cut - 1) >= 5 for value in source)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1")

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("the admitted lifted period opened the old row fold")

    monkeypatch.setattr(temporal, "_fold_rows", forbidden)
    ledger = ResourceLedger()
    packet = temporal.temporal_band(
        exponent, cut, width, rows, 25, ledger=ledger, max_observer_terms=4096
    )
    assert packet["matrix"] == expected
    work = cast(dict[str, int], packet["work"])
    assert work["rows"] == half
    assert work["digits"] == half * width
    assert ledger.nodes == 0


def test_settled_mod25_source_cuts_and_guard() -> None:
    from number_compiler.sequences.antihydra.mahler_pow5_digit_receiver import (
        Pow5DigitReceiver,
    )

    cut, width, exponent = 8, 7, 11
    period = 1 << (cut - 2)
    for prefix in range(period + 1):
        complete, partial, _joins = Pow5DigitReceiver.settled_mod25_period(
            exponent, cut, width, prefix
        )
        assert complete == tuple(sum(_literal(exponent, cut, width, period, 25), ()))
        assert partial == tuple(sum(_literal(exponent, cut, width, prefix, 25), ()))
    for arguments in ((7, 8, 1, 0), (8, 8, 9, 0), (8, 8, 1, period + 1)):
        with pytest.raises(ValueError):
            Pow5DigitReceiver.settled_mod25_period(*arguments)


@pytest.mark.parametrize("modulus,group_exponent", [(5, 60), (25, 300)])
def test_full_period_identity_skips_source_and_short_suffix_is_exact(
    modulus: int, group_exponent: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    cut, width, exponent = 4, 3, 11
    period = 1 << (cut - 2)
    identity_period = group_exponent * period
    assert _literal(exponent, cut, width, identity_period, modulus) == ((1, 0), (0, 1))
    expected = _literal(exponent, cut, width, identity_period - 3, modulus)
    ledger = ResourceLedger()
    packet = temporal.temporal_band(
        exponent,
        cut,
        width,
        identity_period * 10**80 - 3,
        modulus,
        ledger=ledger,
        max_observer_terms=9,
    )
    assert packet["matrix"] == expected
    assert ledger.counters["mahler_cf_temporal_opened_rows"] == 3
    assert ledger.counters["mahler_cf_temporal_opened_digits"] == 9
    assert ledger.counters["mahler_cf_temporal_inverse_suffixes"] == 1

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("an identity or refused action opened the source")

    monkeypatch.setattr(temporal, "pow", forbidden, raising=False)
    ledger = ResourceLedger()
    identity = temporal.temporal_band(
        exponent,
        cut,
        width,
        identity_period * 10**80,
        modulus,
        ledger=ledger,
        max_observer_terms=0,
    )
    assert identity["matrix"] == ((1, 0), (0, 1))
    assert ledger.counters.get("mahler_cf_temporal_opened_rows", 0) == 0
    refused = temporal.temporal_band(
        exponent, cut, width, 2, modulus, ledger=ResourceLedger(), max_observer_terms=5
    )
    assert refused["status"] == "unavailable"


def test_temporal_band_rejects_invalid_scope_and_releases_failed_reservation() -> None:
    for arguments in ((4, 3, 1, 1, 5), (4, 4, 5, 1, 5), (4, 4, 1, 1, 7)):
        with pytest.raises(ValueError):
            temporal.temporal_band(
                *arguments, ledger=ResourceLedger(), max_observer_terms=10
            )
    ledger = ResourceLedger(max_nodes=0)
    with pytest.raises(BlockContextBudgetExceeded):
        temporal.temporal_band(4, 4, 1, 0, 5, ledger=ledger, max_observer_terms=0)
    assert ledger.nodes == 0


@pytest.mark.parametrize("modulus,group_exponent", [(5, 60), (25, 300)])
@pytest.mark.parametrize("inverse", [False, True])
def test_period_compiles_once_with_ordered_tail_and_budget_fallback(
    modulus: int, group_exponent: int, inverse: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    cut, width, exponent = 6, 5, 9
    full_period = 1 << (cut - 2)
    period = full_period // 2 if modulus == 5 else full_period
    residual = 5 * full_period + 3
    rows = group_exponent * full_period - residual if inverse else residual
    expected = _literal(exponent, cut, width, rows, modulus)
    ledger = ResourceLedger()
    packet = temporal.temporal_band(
        exponent,
        cut,
        width,
        rows,
        modulus,
        ledger=ledger,
        max_observer_terms=period * width,
    )
    assert packet["matrix"] == expected
    assert packet["coefficient_count"] == rows * width
    assert packet["work"] == {
        "rows": period,
        "digits": period * width,
        "digit_folds": period * width,
        "matrix_joins": 6 if modulus == 5 else 5,
    }
    assert ledger.nodes == 0

    scratch_bits = 4 * (exponent.bit_length() + rows.bit_length() + 16 * cut + 128)
    tight = ResourceLedger(max_nodes=16 + (scratch_bits + 63) // 64)
    fallback = temporal.temporal_band(
        exponent,
        cut,
        width,
        rows,
        modulus,
        ledger=tight,
        max_observer_terms=residual * width,
    )
    assert fallback["matrix"] == expected
    assert fallback["work"] == {
        "rows": residual,
        "digits": residual * width,
        "digit_folds": residual * width,
        "matrix_joins": 0,
    }
    assert tight.nodes == 0

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("an under-budget action opened source rows")

    monkeypatch.setattr(temporal, "pow", forbidden, raising=False)
    refused = temporal.temporal_band(
        exponent,
        cut,
        width,
        rows,
        modulus,
        ledger=ledger,
        max_observer_terms=period * width - 1,
    )
    assert refused["status"] == "unavailable"

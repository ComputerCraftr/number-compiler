"""Literal controls for the fixed-width modular temporal CF source."""

from __future__ import annotations

import random
from collections.abc import Callable
from typing import cast

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import MatrixEntries
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal
from tests.support.pow5_temporal_oracle import literal_temporal_band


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
            assert packet["matrix"] == literal_temporal_band(
                exponent, cut, width, rows, modulus
            )
            work = cast(dict[str, int], packet["work"])
            assert (
                ledger.counters.get("mahler_cf_temporal_dyadic_rows", 0) == work["rows"]
            )
            assert ledger.nodes == 0


def test_clipped_dyadic_inlet_and_ordered_prefix_match_literal_source() -> None:
    rng = random.Random(7421)
    for cut in range(4, 19):
        for width in (1, cut // 2, cut):
            exponent = cut + rng.randrange(24)
            discard = cut - width
            denominator = 1 << discard
            scale = 5**width
            decimal_modulus = int(10**cut)
            state = pow(5, exponent - cut, 1 << cut)
            for tick in range(19):
                numerator = scale * state
                upper, inlet = divmod(numerator, denominator)
                physical = pow(5, exponent + tick, decimal_modulus)
                assert upper == physical // 10**discard
                next_upper = (5 * upper + (5 * inlet) // denominator) % 10**width
                next_inlet = (5 * inlet) % denominator
                state = 5 * state % (1 << cut)
                assert divmod(scale * state, denominator) == (next_upper, next_inlet)
            for modulus in (5, 25):
                actual, prefix = temporal.fold_temporal_rows(  # pyright: ignore[reportPrivateUsage]
                    exponent, cut, width, modulus, 19, 7
                )
                assert actual == tuple(
                    sum(literal_temporal_band(exponent, cut, width, 19, modulus), ())
                )
                assert prefix == tuple(
                    sum(literal_temporal_band(exponent, cut, width, 7, modulus), ())
                )


def test_dyadic_inlet_refuses_budget_before_any_row(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("an under-budget query opened its dyadic inlet")

    monkeypatch.setattr(temporal, "known_exponent_unit_suffix", forbidden)
    ledger = ResourceLedger()
    packet = temporal.temporal_band(
        1000, 18, 4, 100, 25, ledger=ledger, max_observer_terms=399
    )
    assert packet["status"] == "unavailable"
    assert ledger.nodes == ledger.entries == 0
    assert "mahler_cf_temporal_dyadic_rows" not in ledger.counters


def test_ordered_fold_uses_shared_forward_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.dyadic_unit_phase import (
        known_exponent_unit_suffix,
    )

    calls: list[tuple[int, int, int, int]] = []

    def checked(base: int, exponent: int, precision: int, *, max_bits: int) -> int:
        calls.append((base, exponent, precision, max_bits))
        assert base == 5
        return known_exponent_unit_suffix(5, exponent, precision, max_bits=max_bits)

    monkeypatch.setattr(temporal, "known_exponent_unit_suffix", checked)
    action, prefix = temporal.fold_temporal_rows(19, 8, 5, 25, 12, 4)
    assert calls == [(5, 11, 8, 8)]
    assert action == tuple(sum(literal_temporal_band(19, 8, 5, 12, 25), ()))
    assert prefix == tuple(sum(literal_temporal_band(19, 8, 5, 4, 25), ()))


def test_half_sheet_uses_its_actual_acquisition_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1")
    exponent, cut, width, rows = 14, 11, 10, 1024
    expected = literal_temporal_band(exponent, cut, width, rows, 25)

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("the admitted half-sheet opened the full period")

    monkeypatch.setattr(temporal, "fold_temporal_rows", forbidden)
    refused = temporal.temporal_band(
        exponent,
        cut,
        width,
        rows,
        25,
        ledger=ResourceLedger(),
        max_observer_terms=2559,
    )
    assert refused["status"] == "unavailable"
    admitted = temporal.temporal_band(
        exponent,
        cut,
        width,
        rows,
        25,
        ledger=ResourceLedger(),
        max_observer_terms=2560,
    )
    assert admitted["status"] == "available"
    assert admitted["matrix"] == expected
    work = cast(dict[str, int], admitted["work"])
    assert (work["rows"], work["digits"]) == (256, 2560)


@pytest.mark.parametrize("cut,width", ((8, 1), (8, 8), (9, 4), (10, 10)))
def test_mod25_half_period_transports_both_signed_leading_flips(
    cut: int, width: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    exponent = cut + 3
    period = 1 << (cut - 2)
    half = period // 2
    rows = 3 * period + half + 1
    expected = literal_temporal_band(exponent, cut, width, rows, 25)
    decimal_modulus = int(10**cut)
    source = [pow(5, exponent + offset, decimal_modulus) for offset in range(half)]
    assert any(value // 10 ** (cut - 1) < 5 for value in source)
    assert any(value // 10 ** (cut - 1) >= 5 for value in source)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", "1")

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("the admitted lifted period opened the old row fold")

    monkeypatch.setattr(temporal, "fold_temporal_rows", forbidden)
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
        assert complete == tuple(
            sum(literal_temporal_band(exponent, cut, width, period, 25), ())
        )
        assert partial == tuple(
            sum(literal_temporal_band(exponent, cut, width, prefix, 25), ())
        )
    for arguments in ((7, 8, 1, 0), (8, 8, 9, 0), (8, 8, 1, period + 1)):
        with pytest.raises(ValueError):
            Pow5DigitReceiver.settled_mod25_period(*arguments)


@pytest.mark.validation
def test_native_settled_half_sheet_matches_literal_prefixes() -> None:
    from number_compiler.kernels import native_continuant_module

    terminal = getattr(native_continuant_module(), "settled_mod25_period", None)
    if not callable(terminal):
        pytest.skip("native settled half-sheet extension is unavailable")
    fold = cast(
        "Callable[[int, int, int, int], tuple[MatrixEntries, MatrixEntries, int]]",
        terminal,
    )
    for cut in (8, 9, 10):
        period = 1 << (cut - 2)
        for width in (1, 3, cut):
            for exponent in (cut, cut + 3):
                residue = pow(5, exponent, int(10**cut))
                complete = tuple(
                    sum(literal_temporal_band(exponent, cut, width, period, 25), ())
                )
                for prefix in (0, 1, period // 2, period // 2 + 1, period):
                    full, partial, joins = fold(residue, cut, width, prefix)
                    assert full == complete
                    assert partial == tuple(
                        sum(literal_temporal_band(exponent, cut, width, prefix, 25), ())
                    )
                    assert joins in (2, 4)
    with pytest.raises(ValueError):
        terminal(1, 8, 3, 1)
    with pytest.raises(TypeError):
        terminal(True, 8, 3, 1)


@pytest.mark.parametrize("modulus,group_exponent", [(5, 60), (25, 300)])
def test_full_period_identity_skips_source_and_short_suffix_is_exact(
    modulus: int, group_exponent: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    cut, width, exponent = 4, 3, 11
    period = 1 << (cut - 2)
    identity_period = group_exponent * period
    assert literal_temporal_band(exponent, cut, width, identity_period, modulus) == (
        (1, 0),
        (0, 1),
    )
    expected = literal_temporal_band(exponent, cut, width, identity_period - 3, modulus)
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
    expected = literal_temporal_band(exponent, cut, width, rows, modulus)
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


@pytest.mark.parametrize("modulus,minimum", ((5, 4), (25, 16)))
def test_cut4_relative_inlet_uses_exact_ordered_action(
    monkeypatch: pytest.MonkeyPatch, modulus: int, minimum: int
) -> None:
    expected = {
        (exponent, rows): literal_temporal_band(exponent, 4, 4, rows, modulus)
        for exponent in range(4, 8)
        for rows in (minimum, minimum + 1, 37)
    }

    def no_rows(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("the admitted source reopened physical rows")

    monkeypatch.setattr(temporal, "fold_temporal_rows", no_rows)
    for (exponent, rows), literal in expected.items():
        ledger = ResourceLedger()
        packet = temporal.temporal_band(
            exponent, 4, 4, rows, modulus, ledger=ledger, max_observer_terms=4096
        )
        assert packet["matrix"] == literal
        work = cast(dict[str, int], packet["work"])
        assert work["rows"] == work["digits"] == work["digit_folds"] == 0
        assert work["matrix_joins"] > 0
        assert (
            ledger.counters["mahler_cf_temporal_matrix_joins"] == work["matrix_joins"]
        )
        assert ledger.nodes == ledger.entries == 0


def test_cut4_relative_inlet_preserves_short_and_budget_fallback() -> None:
    for budget in (0, 16, 4096):
        for rows in (3, 4, 15, 16):
            for modulus in (5, 25):
                ledger = ResourceLedger()
                packet = temporal.temporal_band(
                    4, 4, 4, rows, modulus, ledger=ledger, max_observer_terms=budget
                )
                if packet["status"] == "available":
                    assert packet["matrix"] == literal_temporal_band(
                        4, 4, 4, rows, modulus
                    )
                else:
                    assert packet["status"] == "unavailable"
                assert ledger.nodes == ledger.entries == 0


def test_default_half_sheet_before_row_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT", raising=False)
    args = (14, 11, 10, 1024, 25)
    expected = literal_temporal_band(*args)

    def forbidden(*args: object) -> None:
        raise AssertionError("default source reopened the chronological row fold")

    monkeypatch.setattr(temporal, "fold_temporal_rows", forbidden)
    ledger = ResourceLedger()
    actual = temporal.temporal_band(*args, ledger=ledger, max_observer_terms=2560)
    assert actual["matrix"] == expected
    work = actual["work"]
    assert isinstance(work, dict) and work["rows"] == 256
    assert ledger.nodes == ledger.entries == 0


def test_mod5_identity_uses_actual_half_period(monkeypatch: pytest.MonkeyPatch) -> None:
    cut, width = 11, 10
    rows = 60 * (1 << (cut - 3))
    assert literal_temporal_band(cut, cut, width, rows, 5) == ((1, 0), (0, 1))

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("the certified half-period identity opened source")

    monkeypatch.setattr(temporal, "pow", forbidden, raising=False)
    packet = temporal.temporal_band(
        cut, cut, width, rows * 10**80, 5, ledger=ResourceLedger(), max_observer_terms=0
    )
    assert packet["matrix"] == ((1, 0), (0, 1))


def test_mod25_150_wrap_identity_before_source_open(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # All full periods reduce to a square in SL2(F5). The mod-25 lift
    # has exponent five on the identity congruence kernel.
    for cut in (4, 5, 6, 7):
        for width in (1, cut - 1, cut):
            assert literal_temporal_band(
                cut + 3, cut, width, 150 * (1 << (cut - 2)), 25
            ) == ((1, 0), (0, 1))

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("identity opened its physical source")

    monkeypatch.setattr(temporal, "fold_temporal_rows", forbidden)
    monkeypatch.setattr(temporal, "pow", forbidden, raising=False)
    ledger = ResourceLedger()
    result = temporal.temporal_band(
        18,
        18,
        18,
        150 * (1 << 16) * ((1 << 4072) + 1),
        25,
        ledger=ledger,
        max_observer_terms=0,
    )
    assert result["status"] == "available" and result["matrix"] == ((1, 0), (0, 1))
    assert ledger.nodes == ledger.entries == 0

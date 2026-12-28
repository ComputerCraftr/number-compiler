"""Exact, bounded physical ×5 bands from a source-issued H checkpoint."""

from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry.padded_h_selected_band import issued_five_h_band
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_execute_slp
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger


def _literal(seed: int, generation: int) -> str:
    for _ in range(generation):
        seed = 5 * int(str(seed)[::-1])
    return str(seed)[::-1]


def test_issued_five_band_tracks_demanded_twin_source_digits() -> None:
    source = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    changed = list(source)
    changed[129] = "2"
    results: list[tuple[int, ...]] = []
    for word in (source, "".join(changed)):
        seed = int(word[::-1])
        ledger = ResourceLedger()
        owner = ledger.register("five-h-twin", "workspace")
        try:
            with patch(
                "number_compiler.arithmetic.carry.reflected_h_power.decimal_slp_from_cells",
                side_effect=AssertionError("the endpoint must not be built"),
            ):
                result = issued_five_h_band(
                    seed,
                    12,
                    114,
                    21,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=8192,
                    max_projection_work=200000,
                )
            expected = tuple(map(int, _literal(seed, 12)[114:135]))
            assert result.digits == expected
            assert 0 < result.work <= 200000
            assert ledger.account_usage(owner) == (0, 0)
            results.append(result.digits)
        finally:
            ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0
    assert results[0][:15] == results[1][:15]
    assert results[0][15:] != results[1][15:]


@pytest.mark.parametrize("generation", (3, 4, 7, 12, 13))
def test_issued_five_band_preserves_zero_extension_and_final_carry(
    generation: int,
) -> None:
    seed = 123456789
    expected = _literal(seed, generation)
    ledger = ResourceLedger()
    owner = ledger.register("five-h-carry", "workspace")
    try:
        band = issued_five_h_band(
            seed,
            generation,
            0,
            len(expected) + 3,
            ledger=ledger,
            scratch_owner=owner,
            max_state_bits=512,
            max_projection_work=100000,
        )
        assert band.digits == tuple(map(int, expected)) + (0, 0, 0)
        with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
            issued_five_h_band(
                seed,
                generation,
                0,
                len(expected) + 3,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=band.work - 1,
            )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_issued_five_band_preflight_and_alignment_refuse() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("five-h-refuse", "workspace")
    try:
        with patch(
            "number_compiler.arithmetic.carry.padded_h_selected_band.padded_h_execute_slp",
            side_effect=AssertionError("source must not be entered"),
        ):
            with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
                issued_five_h_band(
                    57,
                    13,
                    0,
                    3,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=512,
                    max_projection_work=2,
                )
        with pytest.raises(ValueError, match="not physically aligned"):
            issued_five_h_band(
                57,
                13,
                0,
                3,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=10000,
            )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(("seed", "work_cap"), ((57, 10000), (123456789, 3)))
def test_issued_five_band_fallback_reuses_the_same_h_execution(
    seed: int, work_cap: int
) -> None:
    from number_compiler.arithmetic.carry import padded_h_selected_band

    ledger = ResourceLedger()
    owner = ledger.register("five-h-fallback", "workspace")
    try:
        with patch.object(
            padded_h_selected_band,
            "padded_h_execute_slp",
            wraps=padded_h_execute_slp,
        ) as execute:
            result = issued_five_h_band(
                seed,
                13,
                0,
                3,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=work_cap,
                fallback=True,
            )
        assert execute.call_count == 1
        assert result.fallback and result.fallback_work >= 3
        assert result.work <= work_cap
        assert result.digits == tuple(map(int, _literal(seed, 13)[:3]))
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_five_indexed_decimal_crop_carry_and_withheld_source() -> None:
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.arithmetic.carry import padded_h_indexed_decimal as indexed

    ledger = ResourceLedger()
    owner = ledger.register("indexed-five-output", "workspace")
    arena = LedgerSLPArena(ledger, "indexed-five-output-arena", "arithmetic")
    try:
        for cells in ((1,), (2,), (20,), (99,), (23, 52, 49, 31, 16, 63)):
            root = arena.word(cells)
            value = sum(cell * 100**i for i, cell in enumerate(cells)) * 5
            expected = tuple(map(int, str(value)[::-1]))
            for start in range(len(expected) + 2):
                count = 4
                digits, work = indexed.issued_five_decimal_band(
                    arena,
                    root,
                    start,
                    count,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_work=10000,
                )
                assert digits == tuple(
                    expected[i] if i < len(expected) else 0
                    for i in range(start, start + count)
                )
                assert work >= count
            with patch.object(
                indexed, "symbol_at", side_effect=AssertionError("source entered")
            ):
                with pytest.raises(BlockContextBudgetExceeded, match="work budget"):
                    indexed.issued_five_decimal_band(
                        arena,
                        root,
                        0,
                        4,
                        ledger=ledger,
                        scratch_owner=owner,
                        max_work=3,
                    )
            with patch.object(
                indexed, "symbol_at", side_effect=IndexError("withheld cell")
            ):
                with pytest.raises(IndexError, match="withheld cell"):
                    indexed.issued_five_decimal_band(
                        arena,
                        root,
                        0,
                        1,
                        ledger=ledger,
                        scratch_owner=owner,
                        max_work=10000,
                    )
    finally:
        arena.dispose()
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


def test_five_indexed_fallback_reads_real_twin_without_decimal_slp() -> None:
    from number_compiler.arithmetic.carry import reflected_h_power

    source = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    twin = source[:129] + "2" + source[130:]
    results: list[tuple[int, ...]] = []
    for word in (source, twin):
        seed = int(word[::-1])
        ledger = ResourceLedger()
        owner = ledger.register("indexed-five-twin", "workspace")
        try:
            with patch.object(
                reflected_h_power,
                "decimal_slp_from_cells",
                side_effect=AssertionError("full decimal SLP requested"),
            ):
                band = issued_five_h_band(
                    seed,
                    12,
                    129,
                    6,
                    ledger=ledger,
                    scratch_owner=owner,
                    max_state_bits=8192,
                    max_projection_work=6,
                    fallback=True,
                )
            assert band.fallback
            assert band.fallback_work >= 6
            assert band.digits == tuple(map(int, _literal(seed, 12)[129:135]))
            results.append(band.digits)
            assert ledger.account_usage(owner) == (0, 0)
        finally:
            ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0
    assert results[0] != results[1]


@pytest.mark.parametrize("generation", (3, 4, 7, 12, 13))
@pytest.mark.parametrize("seed", (1, 2, 57, 123456789))
def test_five_indexed_fallback_covers_both_physical_parities(
    seed: int, generation: int
) -> None:
    ledger = ResourceLedger()
    owner = ledger.register("indexed-five-parity", "workspace")
    try:
        expected = tuple(map(int, _literal(seed, generation)))
        for start in (0, 1, max(0, len(expected) - 2), len(expected) + 100):
            band = issued_five_h_band(
                seed,
                generation,
                start,
                3,
                ledger=ledger,
                scratch_owner=owner,
                max_state_bits=512,
                max_projection_work=3,
                fallback=True,
            )
            assert band.fallback
            assert band.digits == tuple(
                expected[i] if i < len(expected) else 0 for i in range(start, start + 3)
            )
        assert ledger.account_usage(owner) == (0, 0)
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0

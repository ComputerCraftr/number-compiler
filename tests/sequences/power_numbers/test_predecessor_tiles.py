"""Literal controls for source-issued periodic predecessor tile readouts."""

from __future__ import annotations

from random import Random

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import fermat as keys
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.power_numbers import predecessor_tiles
from number_compiler.sequences.power_numbers.predecessor_source import (
    predecessor_source,
)
from number_compiler.sequences.power_numbers.predecessor_tiles import (
    PredecessorTileReader,
)
from tests.sequences.power_numbers.support.predecessor import literal_predecessor


@pytest.mark.parametrize(("degree", "shift"), ((3, 1), (3, 2), (5, 1), (5, 4)))
def test_windows_agree_with_literal_polynomial_division(
    degree: int, shift: int
) -> None:
    rng = Random(100 * degree + shift)
    for k in range(8):
        source = predecessor_source(degree, shift, k=k)
        literal = literal_predecessor(degree, shift, k)
        ledger = ResourceLedger(20_000, 20_000)
        with PredecessorTileReader(source, ledger) as reader:
            for _ in range(32):
                start = rng.randrange(source.length)
                count = rng.randrange(1, min(64, source.length - start) + 1)
                assert reader.read_band(start, count) == (literal >> start) & (
                    (1 << count) - 1
                )


def test_same_phase_cut_reuses_tile_without_building_children() -> None:
    source = predecessor_source(5, 1, k=64)
    ledger = ResourceLedger(10_000, 10_000)
    with PredecessorTileReader(source, ledger) as reader:
        first = reader.read_band(0, 64)
        builds = ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS]
        assert reader.read_band(source.period_length, 64) == first
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS] == builds
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_HITS] > 0
        audit = audit_registered_payloads(ledger)
        assert (
            audit.forbidden_future_payloads,
            audit.unbounded_future_integers,
            audit.unknown_payloads,
        ) == (0, 0, 0)


def test_seam_native_miss_and_whole_band_hit(monkeypatch: pytest.MonkeyPatch) -> None:
    source = predecessor_source(5, 1, k=8)
    literal = literal_predecessor(5, 1, 8)
    ledger = ResourceLedger(10_000, 10_000)
    calls = 0

    def native(period: int, segments: tuple[tuple[int, int, int], ...]) -> int:
        nonlocal calls
        calls += 1
        offset = 0
        packed = 0
        for motif, phase, width in segments:
            for index in range(width):
                packed |= ((motif >> ((phase + index) % period)) & 1) << (
                    offset + index
                )
            offset += width
        return packed

    monkeypatch.setattr(
        predecessor_tiles, "periodic_quotient_tile_kernel", lambda: native
    )
    with PredecessorTileReader(source, ledger) as reader:
        start, width = (1 << source.k) - 31, 64
        assert reader.read_band(start, width) == literal >> start & ((1 << width) - 1)
        assert reader.read_band(start, width) == literal >> start & ((1 << width) - 1)
        assert calls == 1
        assert ledger.counters[keys.FERMAT_PREDECESSOR_NATIVE_CALLS] == 1
        assert ledger.counters[keys.FERMAT_PREDECESSOR_SEAM_HITS] == 1
        assert ledger.counters.get(keys.FERMAT_PREDECESSOR_TILE_BUILDS, 0) == 0


def test_seam_joins_existing_pieces_before_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = predecessor_source(5, 1, k=8)
    ledger = ResourceLedger(10_000, 10_000)
    monkeypatch.setattr(
        predecessor_tiles, "periodic_quotient_tile_kernel", lambda: None
    )
    with PredecessorTileReader(source, ledger) as reader:
        boundary = 1 << source.k
        before = reader.read_band(boundary - 32, 32)
        after = reader.read_band(boundary, 32)
        builds = ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS]

        def forbidden() -> None:
            pytest.fail("native dispatched before resident dyadic pieces")

        monkeypatch.setattr(
            predecessor_tiles, "periodic_quotient_tile_kernel", forbidden
        )
        assert reader.read_band(boundary - 32, 64) == before | after << 32
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS] == builds
        assert ledger.counters[keys.FERMAT_PREDECESSOR_SEAM_HITS] == 1


def test_source_mutation_and_invalid_bands_fail_closed() -> None:
    source = predecessor_source(3, 1, k=6)
    reader = PredecessorTileReader(source, ResourceLedger(10_000, 10_000))
    try:
        for start, count in ((-1, 1), (0, 65), (source.length, 1)):
            with pytest.raises(ValueError):
                reader.read_band(start, count)
        object.__setattr__(source, "phase", 5)
        with pytest.raises(ValueError, match="foreign or changed"):
            reader.read_band(0, 1)
    finally:
        reader.close()


@pytest.mark.parametrize(("degree", "shift"), ((3, 1), (3, 2), (5, 1), (5, 4)))
def test_negacyclic_fold_matches_literal_and_large_rational_source(
    degree: int, shift: int
) -> None:
    for k in (0, 1, 4, 8, 64):
        source = predecessor_source(degree, shift, k=k)
        width = 17
        modulus = (1 << width) + 1
        if k < 10:
            expected = literal_predecessor(degree, shift, k) % modulus
        else:
            denominator = -source.denominator
            combined = denominator * modulus
            numerator = (
                sum(
                    coefficient * pow(2, index * (1 << k), combined)
                    for index, coefficient in enumerate(source.numerator)
                )
                % combined
            )
            assert numerator % denominator == 0
            expected = -(numerator // denominator) % modulus
        with PredecessorTileReader(source, ResourceLedger(20_000, 20_000)) as reader:
            result = reader.fermat_fold(width)
            assert result.length == source.length
            assert result.residue == expected


@pytest.mark.parametrize(("degree", "shift"), ((3, 1), (3, 2), (5, 1), (5, 4)))
@pytest.mark.parametrize("width", (1, 7, 17))
def test_cyclic_fold_matches_literal_and_large_rational_source(
    degree: int, shift: int, width: int
) -> None:
    for k in (0, 1, 4, 8, 64):
        source = predecessor_source(degree, shift, k=k)
        modulus = (1 << width) - 1
        if k < 10:
            expected = literal_predecessor(degree, shift, k) % modulus
        else:
            denominator = -source.denominator
            combined = denominator * modulus
            numerator = (
                sum(
                    coefficient * pow(2, index * (1 << k), combined)
                    for index, coefficient in enumerate(source.numerator)
                )
                % combined
            )
            assert numerator % denominator == 0
            expected = -(numerator // denominator) % modulus
        with PredecessorTileReader(source, ResourceLedger(20_000, 20_000)) as reader:
            assert reader.cyclic_fold(width) == expected

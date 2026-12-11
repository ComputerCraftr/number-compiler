"""Literal controls for source-issued periodic predecessor tile readouts."""

from __future__ import annotations

import platform
import sys
from random import Random

import pytest

from number_compiler import kernels
from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import fermat as keys
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.power_numbers import predecessor_tiles
from number_compiler.sequences.power_numbers.predecessor_source import (
    PredecessorSource,
    predecessor_source,
)
from number_compiler.sequences.power_numbers.predecessor_tiles import (
    PredecessorTileReader,
)
from tests.sequences.power_numbers.support.predecessor import literal_predecessor


def test_periodic_kernel_default_and_overrides(monkeypatch: pytest.MonkeyPatch) -> None:
    from types import SimpleNamespace

    calls: list[int] = []

    def kernel(period: int, _segments: tuple[tuple[int, int, int], ...]) -> int:
        calls.append(period)
        return 7

    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(platform, "machine", lambda: "arm64")
    monkeypatch.setattr(
        kernels,
        "_native_power_quotient_module",
        lambda: SimpleNamespace(pack_periodic_segments=kernel),
    )
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT", raising=False)
    default = kernels.periodic_quotient_tile_kernel()
    assert default is not None and default(7, ((1, 0, 3),)) == 7
    assert calls == [7]
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT", "0")
    assert kernels.periodic_quotient_tile_kernel() is None
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT", raising=False)
    assert kernels.periodic_quotient_tile_kernel() is None
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT", "1")
    assert kernels.periodic_quotient_tile_kernel() is not None
    monkeypatch.setattr(kernels, "_native_power_quotient_module", lambda: None)
    assert kernels.periodic_quotient_tile_kernel() is None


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


def test_unaligned_source_cut_reuses_retained_cover(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = predecessor_source(5, 4, k=8)
    literal = literal_predecessor(5, 4, 8)
    ledger = ResourceLedger(10_000, 10_000)
    with PredecessorTileReader(source, ledger) as reader:
        assert reader.read_band(5, 64) == (literal >> 5) & ((1 << 64) - 1)
        builds = ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS]

        def forbidden(*_args: object) -> None:
            pytest.fail("a covered unaligned cut opened children")

        monkeypatch.setattr(reader, "_tile", forbidden)
        assert reader.read_band(15, 32) == (literal >> 15) & ((1 << 32) - 1)
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS] == builds
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_HITS] > 0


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


def test_real_mersenne_seam_cuts_inside_resident_source_tiles(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    resolution = CanonicalSequenceCompiler().resolve_special_theorem("mersenne", 223)
    assert resolution.quotient_factor is not None
    recipe = resolution.quotient_factor.source_recipe
    assert recipe is not None
    source = recipe.terms[0].source
    assert (source.degree, source.shift, source.k) == (5, 4, 5)
    literal = literal_predecessor(5, 4, 5)
    ledger = ResourceLedger(10_000, 10_000)
    with PredecessorTileReader(source, ledger) as reader:
        assert reader.read_band(96, 32) == (literal >> 96) & ((1 << 32) - 1)
        assert reader.read_band(128, 16) == (literal >> 128) & ((1 << 16) - 1)
        builds = ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS]

        def forbidden(*_args: object) -> None:
            pytest.fail("a covered seam opened a child tile or native leaf")

        monkeypatch.setattr(PredecessorTileReader, "_tile", forbidden)
        monkeypatch.setattr(
            predecessor_tiles, "periodic_quotient_tile_kernel", forbidden
        )
        assert reader.read_band(111, 32) == (literal >> 111) & ((1 << 32) - 1)
        assert ledger.counters[keys.FERMAT_PREDECESSOR_TILE_BUILDS] == builds
        assert ledger.counters[keys.FERMAT_PREDECESSOR_SEAM_HITS] == 1
        object.__setattr__(source, "phase", (source.phase + 1) % 6)
        with pytest.raises(ValueError, match="foreign or changed"):
            reader.read_band(111, 32)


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


def _expected_fold(source: PredecessorSource, modulus: int) -> int:
    if source.k < 10:
        return literal_predecessor(source.degree, source.shift, source.k) % modulus
    denominator = -source.denominator
    combined = denominator * modulus
    numerator = (
        sum(
            coefficient * pow(2, index * (1 << source.k), combined)
            for index, coefficient in enumerate(source.numerator)
        )
        % combined
    )
    assert numerator % denominator == 0
    return -(numerator // denominator) % modulus


@pytest.mark.parametrize(("degree", "shift"), ((3, 1), (3, 2), (5, 1), (5, 4)))
@pytest.mark.parametrize(
    ("width", "wrap"),
    [(1, 1), (7, 1), (17, 1), (17, -1)],
    ids=("cyclic-1", "cyclic-7", "cyclic-17", "negacyclic-17"),
)
def test_fold_matches_literal_and_large_rational_source(
    degree: int, shift: int, width: int, wrap: int
) -> None:
    for k in (0, 1, 4, 8, 64):
        source = predecessor_source(degree, shift, k=k)
        expected = _expected_fold(source, (1 << width) - wrap)
        with PredecessorTileReader(source, ResourceLedger(20_000, 20_000)) as reader:
            if wrap == 1:
                assert reader.cyclic_fold(width) == expected
            else:
                result = reader.fermat_fold(width)
                assert result.length == source.length
                assert result.residue == expected

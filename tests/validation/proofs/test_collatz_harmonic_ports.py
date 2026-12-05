"""Binary jet and spatial response controls with explicit extended sweeps."""

import json
from collections.abc import Callable

import pytest

from devtools.experiments.collatz.collatz_harmonic_probe import (
    death,
    phase_normalization,
    spatial,
    temporal,
    temporal_sources,
)


def test_harmonic_identities_cover_each_phase_and_sentinel_depth() -> None:
    radix = 64
    sentinel = 21
    two_sentinels = sentinel * (1 + radix)
    sources = (
        *range(1, radix, 2),
        sentinel + 2 * radix,
        two_sentinels,
        two_sentinels + 3 * radix**2,
        (1 << 16) - 1,
    )
    assert temporal_sources(sources) == {
        "sources": len(sources),
        "nonempty_tails": len(sources) - 2,
        "empty_tails": 2,
        "even_normalized_tails": 1,
        "phases": list(range(6)),
    }


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@pytest.mark.parametrize("chunk", range(16))
def test_all_odd_sixteen_bit_harmonic_identities(
    chunk: int, record_testsuite_property: Callable[[str, object], None]
) -> None:
    result = temporal(chunk)
    assert result["sources"] == 2048
    record_testsuite_property(f"collatz_temporal_chunk_{chunk}", json.dumps(result))


def test_spatial_response_projection_composes_all_short_ports() -> None:
    assert spatial(max_length=3)["length_counts"] == [5, 17, 53]


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
def test_complete_spatial_response_projection(
    record_testsuite_property: Callable[[str, object], None],
) -> None:
    result = spatial()
    assert result["length_counts"] == [5, 17, 53, 161, 485, 1457, 3752, 7568]
    record_testsuite_property("collatz_spatial_response", json.dumps(result))


def test_all_residual_phase_deaths() -> None:
    assert death()["phase_sequences"] == 7776


def test_exact_extent_is_not_part_of_harmonic_action_identity() -> None:
    assert phase_normalization() == {
        "occurrence_extents": 32,
        "wire_action_ids": 8,
        "output_action_ids": 4,
        "wire_potential_reuses": 24,
        "output_potential_reuses": 28,
    }

"""Source-bound divisor exclusions for the M13 prime decision."""

from __future__ import annotations

from dataclasses import replace
from math import isqrt

import pytest

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.sequences.power_numbers.admission import _admit_prime_exponent
from number_compiler.sequences.power_numbers.certificate import (
    mersenne_depth_certificate,
)
from number_compiler.sequences.power_numbers.mersenne_progression import (
    M13_PROGRESSION,
    verify_mersenne_progression,
)
from number_compiler.sequences.power_numbers.terminal_threshold import (
    terminal_threshold_probe,
)


def test_m13_checked_progression_matches_independent_full_divisor_oracle() -> None:
    candidate = (1 << 13) - 1
    assert all(candidate % divisor for divisor in range(2, isqrt(candidate) + 1))
    admission = _admit_prime_exponent(13)
    assert admission is not None
    assert verify_mersenne_progression(admission, 13, M13_PROGRESSION)
    summary = mersenne_depth_certificate(13)
    assert (summary.status, summary.method) == (
        "prime",
        "terminal-threshold:mersenne-source-divisor-progression",
    )
    assert summary.specialization_raw_squarings is None
    assert summary.construction_raw_squarings is None
    assert summary.carrier_enumeration == "not-performed"
    resolution = CanonicalSequenceCompiler().resolve_special_theorem("mersenne", 13)
    assert resolution.decided and resolution.primality == summary


@pytest.mark.parametrize(
    "mutation",
    [
        {"exponent": 7},
        {"candidate": 8190},
        {"stride": 13},
        {"square_root": 89},
        {"square_root": 91},
        {"residues": ((27, 10), (53, 29))},
        {"residues": ((27, 10), (53, 29), (79, 0))},
        {"residues": ((27, 10), (53, 28), (79, 54))},
        {"residues": ((27, 10), (79, 54), (53, 29))},
    ],
)
def test_changed_or_incomplete_progression_is_rejected(
    mutation: dict[str, object],
) -> None:
    admission = _admit_prime_exponent(13)
    assert admission is not None
    assert not verify_mersenne_progression(
        admission,
        13,
        replace(M13_PROGRESSION, **mutation),  # type: ignore[arg-type]
    )
    with pytest.raises(ValueError, match="foreign or stale"):
        verify_mersenne_progression(admission, 7, M13_PROGRESSION)


def test_missing_progression_does_not_become_prime(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import mersenne_progression

    monkeypatch.setattr(
        mersenne_progression,
        "M13_PROGRESSION",
        replace(M13_PROGRESSION, candidate=8190),
    )
    result = terminal_threshold_probe("mersenne", 13)
    assert result.status == "UNKNOWN"
    assert result.source_demand is not None
    with pytest.raises(ValueError, match="max_candidate_bits"):
        mersenne_depth_certificate(13, max_candidate_bits=12)

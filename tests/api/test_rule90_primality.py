"""Rule 60 and Rule 90 use symbolic Fermat factors without row expansion."""

import pytest

from number_compiler import CanonicalSequenceCompiler
from number_compiler.arithmetic.automata import lucas_rank
from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
from number_compiler.sequences.power_numbers.lucas_word_primality import (
    lucas_word_primality,
)
from number_compiler.sequences.power_numbers.numbers import FermatNumberSpec


def test_rule90_product_is_composite_without_expanding_row(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> bytes:
        raise AssertionError("materialized Rule 90 row")

    monkeypatch.setattr(lucas_rank, "rule90_source_window", forbidden)
    assert lucas_word_primality(MaskedFace(0)).status == "unit"
    for index in range(1, 32):
        result = lucas_word_primality(MaskedFace(index))
        literal = sum(1 << (2 * j) for j in range(index + 1) if j & ~index == 0)
        if index.bit_count() >= 2:
            assert result.status == "composite"
            factor = result.factor
            assert isinstance(factor, FermatNumberSpec)
            divisor = factor.materialize(max_bits=64)
            assert 1 < divisor < literal and literal % divisor == 0
        else:
            assert result.status in ("prime", "composite")
    huge = lucas_word_primality(MaskedFace((1 << 4095) | (1 << 4094)))
    assert huge.status == "composite"
    assert huge.factor == FermatNumberSpec(4095)


def test_rule90_single_factor_uses_existing_authority_and_unknown() -> None:
    prime = lucas_word_primality(MaskedFace(1))
    assert prime.status == "prime"
    composite = lucas_word_primality(MaskedFace(16))
    assert composite.status == "composite" and composite.factor == 641
    unresolved = lucas_word_primality(MaskedFace(64))
    assert unresolved.status == "unknown" and unresolved.factor is None
    with pytest.raises(ValueError, match="unshifted"):
        lucas_word_primality(MaskedFace(1, 2))


def test_rule60_recurrence_and_symbolic_factor() -> None:
    row = 1
    for index in range(16):
        result = lucas_word_primality(MaskedFace(index), offset=0)
        literal = sum(1 << j for j in range(index + 1) if j & ~index == 0)
        assert row == literal and result.offset == 0 and result.rule == "rule60"
        if index == 0:
            assert result.status == "unit"
        elif index.bit_count() > 1:
            assert result.status == "composite"
            assert isinstance(result.factor, FermatNumberSpec)
            factor = result.factor.materialize(max_bits=64)
            assert 1 < factor < row and row % factor == 0
        row ^= row << 1
    assert lucas_word_primality(MaskedFace(1), offset=0).status == "prime"
    with pytest.raises(ValueError, match="spacing"):
        lucas_word_primality(MaskedFace(1), offset=2)
    with pytest.raises(ValueError, match="spacing"):
        lucas_word_primality(MaskedFace(1), offset=True)


def test_public_rule90_demand_reuses_fermat_theorem_owner() -> None:
    owner = CanonicalSequenceCompiler()
    assert owner.resolve_rule90_primality(MaskedFace(16)).factor == 641
    assert owner.theorem_cache_size == 1
    assert owner.resolve_rule60_primality(MaskedFace(1)).status == "prime"
    assert owner.resolve_rule60_primality(MaskedFace(1)).rule == "rule60"
    assert owner.resolve_rule90_primality(MaskedFace(1)).rule == "rule90"
    assert owner.resolve_rule60_primality(MaskedFace(3)).status == "composite"
    assert (
        owner.resolve_rule90_primality(MaskedFace(16), max_candidate_bits=32).status
        == "unknown"
    )


def test_public_names_distinguish_adjacent_and_spaced_sources() -> None:
    owner = CanonicalSequenceCompiler()
    adjacent = owner.resolve_rule60_primality(MaskedFace(3))
    spaced = owner.resolve_rule90_primality(MaskedFace(3))
    assert (adjacent.rule, adjacent.factor) == ("rule60", FermatNumberSpec(0))
    assert (spaced.rule, spaced.factor) == ("rule90", FermatNumberSpec(1))

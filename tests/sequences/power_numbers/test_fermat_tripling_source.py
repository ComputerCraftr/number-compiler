"""Source-bound fixed-tripling ring projection and signed seam checks."""

from dataclasses import replace

import pytest

from number_compiler.sequences.power_numbers.fermat_tripling_source import (
    issue_tripling_projection,
)


@pytest.mark.parametrize("index", range(5))
@pytest.mark.parametrize("steps", (1, 2, 11))
def test_source_projection_matches_independent_integer_arithmetic(
    index: int, steps: int
) -> None:
    level = (1 << index) - 1
    projection = issue_tripling_projection(index, level, steps, wrap_bits=8)
    modulus = (1 << (1 << index)) + 1
    root = pow(3, 1 << level, modulus)
    exact = root * 3**steps
    assert projection.producer_verified
    assert projection.source_residue == root
    assert projection.endpoint_residue == exact % modulus
    assert projection.canonical_source_wrap == (exact // modulus) % 256
    high, low = divmod(3 * root, modulus - 1)
    assert (projection.inlet_low, projection.inlet_high_correction) == (low, -high)
    assert (low - high) % modulus == (3 * root) % modulus
    assert projection.packet()["matrix_report_version"] == 3
    assert "raw_source_carry" not in projection.packet()
    assert projection.packet()["primality_authority"] is False


def test_projection_authority_bounds_and_minus_one() -> None:
    projection = issue_tripling_projection(4, 15, 1)
    assert projection.endpoint_bits((0, projection.width)) == (
        projection.endpoint_residue & 1,
        projection.endpoint_residue >> projection.width,
    )
    minus_one = issue_tripling_projection(1, 1, 4)
    assert minus_one.endpoint_residue == 1 << minus_one.width
    assert minus_one.endpoint_bits((0, minus_one.width)) == (0, 1)
    for changed in (
        replace(projection, endpoint_residue=0),
        replace(projection, inlet_high_correction=1),
        replace(projection, source=replace(projection.source, level=0)),
    ):
        with pytest.raises(ValueError, match="unissued"):
            changed.packet()
    for index, level, steps, bits in ((9, 511, 1, 0), (2, 3, 0, 0), (2, 3, 1, 257)):
        with pytest.raises(ValueError, match="work bound"):
            issue_tripling_projection(index, level, steps, wrap_bits=bits)


def test_projection_wrap_precision_endpoints() -> None:
    without_wrap = issue_tripling_projection(2, 3, 11, wrap_bits=0)
    maximal = issue_tripling_projection(2, 3, 11, wrap_bits=256)
    assert without_wrap.canonical_source_wrap is None
    assert maximal.canonical_source_wrap == (16 * 3**11 // 17) % (1 << 256)
    assert without_wrap.endpoint_residue == maximal.endpoint_residue


@pytest.mark.parametrize("wrap_bits", (1, 8, 256))
def test_projection_composes_the_receiving_residue_and_low_wrap(wrap_bits: int) -> None:
    first = issue_tripling_projection(8, 255, 63, wrap_bits=wrap_bits)
    whole = issue_tripling_projection(8, 255, 4096, wrap_bits=wrap_bits)
    gain = 3 ** (4096 - 63)
    next_wrap, next_endpoint = divmod(gain * first.endpoint_residue, first.modulus)
    assert whole.endpoint_residue == next_endpoint
    assert first.canonical_source_wrap is not None
    assert whole.canonical_source_wrap == (
        gain * first.canonical_source_wrap + next_wrap
    ) % (1 << wrap_bits)


def test_fermat_seven_refuses_nonterminal_levels_with_equal_rule90_defects() -> None:
    for level in (6, 7):
        with pytest.raises(ValueError, match="work bound"):
            issue_tripling_projection(7, level, 1)


def test_signed_cut_rejects_a_different_issued_source() -> None:
    projection = issue_tripling_projection(4, 15, 11)
    equal = issue_tripling_projection(4, 15, 11)
    assert equal.packet() == projection.packet()
    original = projection.source
    object.__setattr__(projection, "source", equal.source)
    try:
        with pytest.raises(ValueError, match="unissued"):
            projection.packet()
    finally:
        object.__setattr__(projection, "source", original)
    assert projection.producer_verified


@pytest.mark.parametrize("index", range(9))
def test_registered_roots_bind_exact_source_and_wrap(index: int) -> None:
    level = (1 << index) - 1
    modulus = (1 << (1 << index)) + 1
    source = pow(3, 1 << level, modulus)
    projection = issue_tripling_projection(index, level, 4096, wrap_bits=64)
    expected = source * 3**4096
    assert projection.source_residue == source
    assert projection.endpoint_residue == expected % modulus
    assert projection.canonical_source_wrap == (expected // modulus) % (1 << 64)


def test_tripling_receipt_rejects_mutation_and_foreign_source() -> None:
    from number_compiler.sequences.power_numbers.fermat_tripling_source import (
        ROOT_RECEIPT_ASSET,
        decode_tripling_roots,
    )
    from number_compiler.sequences.power_numbers.projected_character import (
        read_certificate,
    )

    payload = read_certificate(ROOT_RECEIPT_ASSET, 197)
    assert payload is not None
    assert len(decode_tripling_roots(payload)) == 9
    for changed in (
        payload[:-1],
        payload.replace(b'"base":3', b'"base":5'),
        payload + b" ",
    ):
        with pytest.raises(ValueError, match="proof export"):
            decode_tripling_roots(changed)

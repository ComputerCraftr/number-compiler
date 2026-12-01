"""Independent controls for the Fermat square's demanded low band."""

from dataclasses import replace
from random import Random

import pytest

from devtools.experiments.power_numbers.fermat_square_band import (
    FermatSquareBand,
    all_ones_square_seam,
    project_fermat_square_low,
)
from number_compiler.arithmetic.automata.program_word import from_runs


def _check_full_square(
    source: int, width: int, bits: int, square: int, low: int, high: int
) -> FermatSquareBand:
    result = project_fermat_square_low(source, width, bits)
    assert result.signed == (low - high) % (1 << bits)
    assert result.canonical == square % ((1 << width) + 1) % (1 << bits)
    return result


def test_small_square_bands_match_independent_full_square() -> None:
    for width in (2, 4, 8):
        block = 1 << width
        for source in range(block + 1):
            square = source * source
            high, low = divmod(square, block)
            for bits in (1, width):
                result = _check_full_square(source, width, bits, square, low, high)
                signed_only = project_fermat_square_low(
                    source, width, bits, canonical=False
                )
                assert signed_only.signed == result.signed
                assert signed_only.canonical is None
                assert signed_only.normalization_bits == 0
                assert signed_only.limb_products <= result.limb_products


def test_random_and_boundary_bands_match_independent_full_square() -> None:
    random = Random(712)
    for width in (16, 32, 64, 128, 256, 512, 1024):
        block = 1 << width
        sources = [0, 1, 2, block // 2, block - 2, block - 1, block]
        sources.extend(random.randrange(block + 1) for _ in range(24))
        for source in sources:
            square = source * source
            high, low = divmod(square, block)
            for bits in (1, 4, min(16, width)):
                result = _check_full_square(source, width, bits, square, low, high)
                assert result.source_limbs_touched <= result.source_limbs_read
                assert result.limb_products <= 1_000_000


def test_carry_interval_and_normalization_widening_are_distinct() -> None:
    # Equal leading low/high halves force normalization to inspect further bits.
    # This case also forces inlet ambiguity beyond the nearest diagonal.
    cases = [
        project_fermat_square_low(source, 32, 4)
        for source in (0, 1, 0x81400001, 0x81400101, 0xFFFFFFFF, 0x63DD96E2)
    ]
    assert cases[0].normalization_bits == 32
    assert cases[-1].carry_widened_limbs == 2
    assert cases[2].signed != cases[3].signed


def test_bounded_real_pepin_penultimate_sources() -> None:
    for index in range(4, 13):
        width = 1 << index
        block = 1 << width
        source = pow(3, 1 << (width - 2), block + 1)
        result = project_fermat_square_low(source, width, 16, canonical=False)
        terminal = source * source % (block + 1)
        assert result.signed == (
            (source * source & (block - 1)) - (source * source >> width)
        ) % (1 << 16)
        if result.signed != (1 << 16) - 1:
            assert terminal != block
        assert (result.signed == (1 << 16) - 1) == (index == 4)
        assert result.limb_products <= (width // 16) * 4


def test_repeat_seam_uses_authenticated_compact_word() -> None:
    radix = 1 << 16
    for count in range(1, 65):
        source = from_runs(((radix - 1, count),))
        assert all_ones_square_seam(source) == count * (radix - 1) - 1
        square = ((1 << (16 * count)) - 1) ** 2
        high = square >> (16 * count)
        high_coefficients = sum(
            (radix - 1) ** 2 << (16 * (left + right - count))
            for left in range(count)
            for right in range(count - left, count)
        )
        assert high - high_coefficients == all_ones_square_seam(source)
        compact = project_fermat_square_low(source, 16 * count, 16)
        dense = project_fermat_square_low((1 << (16 * count)) - 1, 16 * count, 16)
        assert (compact.signed, compact.canonical, compact.seam_carry) == (
            dense.signed,
            dense.canonical,
            dense.seam_carry,
        )
        assert compact.limb_products == compact.source_limbs_read == 0
    huge = from_runs(((radix - 1, 1 << 512),))
    assert all_ones_square_seam(huge) == (1 << 512) * (radix - 1) - 1
    huge_band = project_fermat_square_low(huge, 16 * (1 << 512), 16)
    assert (huge_band.signed, huge_band.canonical) == (3, 4)
    assert huge_band.seam_carry == (1 << 512) * (radix - 1) - 1
    assert huge_band.limb_products == huge_band.source_limbs_read == 0
    assert (
        project_fermat_square_low(huge, 16 * (1 << 512), 16, canonical=False).canonical
        is None
    )
    with pytest.raises(ValueError, match="does not match"):
        project_fermat_square_low(huge, 16, 4)
    with pytest.raises(ValueError, match="foreign or stale"):
        project_fermat_square_low(replace(huge), 16 * (1 << 512), 16)
    with pytest.raises(ValueError, match="all-one"):
        all_ones_square_seam(from_runs(((radix - 2, 4),)))
    with pytest.raises(ValueError, match="foreign or stale"):
        all_ones_square_seam(replace(huge))


def test_geometry_and_work_budget_refuse_without_fallback() -> None:
    for source, width, bits in ((-1, 16, 1), (65538, 16, 1), (1, 16, 0), (1, 16, 17)):
        with pytest.raises(ValueError):
            project_fermat_square_low(source, width, bits)
    with pytest.raises(ValueError, match="limb-product budget"):
        project_fermat_square_low(0x81400001, 32, 4, max_limb_products=0)
    with pytest.raises(ValueError, match="limb-product budget"):
        project_fermat_square_low(1, 16, 4, max_limb_products=-1)
    with pytest.raises(TypeError, match="Boolean"):
        project_fermat_square_low(1, 16, 4, canonical=1)  # type: ignore[arg-type]

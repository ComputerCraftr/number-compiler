"""A repeated checked one-digit view can be reused without a new read."""

from dataclasses import replace
from fractions import Fraction
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import EOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8.fixed_marker_band import fixed_marker_band
from number_compiler.sequences.xor_rev8.fixed_marker_query import checked_integer_prefix
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    CheckedMarkerView,
    FixedMarkerSourceCache,
)


@pytest.mark.parametrize(
    ("source", "multiplier", "boundary", "floor", "reads"),
    (
        (Fraction(8, 7), 2, 2042, 5, 3),
        (Fraction(8, 7), 3, 2078, 5, 3),
        (RootSeed(2, Fraction(2)), 2, 27938, 4, 3),
        (RootSeed(2, Fraction(2)), 3, 27958, 4, 3),
        (PiOffset(120), 2, 21610, 277, 3),
        (PiOffset(120), 3, 21610, 3751, 3),
    ),
)
def test_verified_first_view_preserves_floor_and_first_budget_refusal(
    source: Fraction | RootSeed | PiOffset,
    multiplier: int,
    boundary: int,
    floor: int,
    reads: int,
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(BudgetExhausted):
        compiler.xor_real(source, multiplier, max_work=boundary - 1).high_support(
            high_scan=12, fractional_digits=12
        )
    with patch(
        "number_compiler.api.xor_real.fixed_marker_band", wraps=fixed_marker_band
    ) as observed:
        result = compiler.xor_real(source, multiplier, max_work=boundary).high_support(
            high_scan=12, fractional_digits=12
        )
    assert result.integer_component == result.floor_value == floor
    assert observed.call_count == reads


def test_inconsistent_high_seam_cannot_select_first_view() -> None:
    source = PiOffset(120)
    work = (1_000_000 - 12 - 12 - 130) // 4
    first = fixed_marker_band(
        source, 2, 0, 1, max_state_bits=4096, max_work=work, max_tail_digits=128
    )
    high = fixed_marker_band(
        source,
        2,
        first.integer_width,
        12,
        max_state_bits=4096,
        max_work=work,
        max_tail_digits=128,
        certify_high=True,
    )
    forged = replace(high, zero_from_exponent=1)
    with (
        patch(
            "number_compiler.api.xor_real.fixed_marker_band",
            side_effect=[first, forged],
        ),
        pytest.raises(ValueError, match="outside its checked scan"),
    ):
        NumberCompiler(shared_cache=False).xor_real(source, 2).high_support(
            high_scan=12, fractional_digits=12
        )


@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize(
    "source",
    (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120), EOffset(), EOffset(120)),
)
def test_checked_views_compose_and_preserve_exact_third_read_cost(
    source: Fraction | RootSeed | PiOffset | EOffset, multiplier: int
) -> None:
    cache = FixedMarkerSourceCache(source, 8192)
    first = fixed_marker_band(
        source,
        multiplier,
        0,
        1,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        allow_native=False,
        _source_cache=cache,
    )
    first_view = cache.last_checked
    assert first_view is not None
    high = fixed_marker_band(
        source,
        multiplier,
        first.integer_width,
        12,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        allow_native=False,
        certify_high=True,
        _source_cache=cache,
    )
    high_view = cache.last_checked
    limit = high.zero_from_exponent
    assert high_view is not None and limit is not None and limit > 0
    third = fixed_marker_band(
        source,
        multiplier,
        0,
        limit,
        max_state_bits=8192,
        max_work=1_000_000,
        max_tail_digits=64,
        allow_native=False,
        _source_cache=cache,
    )
    third_view = cache.last_checked
    assert third_view is not None
    extra = max(0, limit - len(first_view.witness.first_product_lsd))
    if isinstance(source, EOffset) and multiplier == 3:
        assert limit == first.integer_width + 2
    cost = first_view.work + 7 * (limit - 1) + 3 * extra

    def compose(work: int, later: CheckedMarkerView) -> tuple[int, ...] | None:
        return checked_integer_prefix(
            first_view,
            later,
            source=source,
            max_state_bits=8192,
            width=first.integer_width,
            limit=limit,
            multiplier=multiplier,
            work=work,
            first_digits=first.digits,
            high_digits=high.digits,
        )

    if limit - first.integer_width > len(first_view.witness.fraction_msd):
        # The scalar source requested just one digit. A longer prefix would
        # require a new floor and cannot be priced as a product extension.
        assert source == EOffset(120) and multiplier == 3
        assert compose(third_view.work, high_view) is None
        assert third_view.work == 418
        assert third.digits == (2, 4, 2, 7, 1)
        return
    assert third_view.work == cost
    assert compose(cost, high_view) == third.digits
    assert compose(cost - 1, high_view) is None
    with pytest.raises(BudgetExhausted):
        fixed_marker_band(
            source,
            multiplier,
            0,
            limit,
            max_state_bits=8192,
            max_work=cost - 1,
            max_tail_digits=64,
            allow_native=False,
            _source_cache=cache,
        )
    for forged in (
        replace(high_view, source=Fraction(9, 7)),
        replace(high_view, max_state_bits=8191),
        replace(high_view, multiplier=5 - multiplier),
        replace(high_view, start=high_view.start + 1),
    ):
        with pytest.raises(ValueError, match="binding"):
            compose(cost, forged)
    wrong_carry = (high_view.witness.incoming + 1) % multiplier
    forged = replace(
        high_view, witness=replace(high_view.witness, incoming=wrong_carry)
    )
    with pytest.raises(ValueError, match="carry seam"):
        compose(cost, forged)

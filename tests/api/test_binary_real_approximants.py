"""Exact binary phase controls use the real rational reverse-add owner."""

from fractions import Fraction
from math import isqrt

from number_compiler.api.number_api import NumberCompiler


def _reverse_width(value: int, width: int) -> int:
    result = 0
    for _ in range(width):
        result = 2 * result + value % 2
        value //= 2
    return result


def _actual(compiler: NumberCompiler, seed: Fraction, ticks: int) -> Fraction:
    return compiler.nth_rational_reverse_add(
        seed, ticks, 2, max_steps=4, max_state_bits=256
    )


def test_binary_two_sided_periodic_approximants() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for n in range(1, 6):
        base = 2**n
        for prefix in range(base):
            reflected = _reverse_width(prefix, n)
            complement = Fraction(base * prefix + base - 1 - reflected, base**2 - 1)
            source = 1 + complement
            assert Fraction(prefix, base) <= complement < Fraction(prefix + 1, base)
            assert _actual(compiler, source, 1) == 3 - complement
            assert _actual(compiler, source, 2) == 3 * source

            denominator = 2 * base**2 - 1
            fraction = Fraction(2 * base * prefix, denominator)
            backward = Fraction(reflected, denominator)
            assert fraction + 2 * backward < 1
            if prefix == 0:
                assert _actual(compiler, Fraction(1), 1) == 2
                continue
            source = 1 + fraction
            assert Fraction(prefix, base) <= fraction < Fraction(prefix + 1, base)
            assert _actual(compiler, source, 1) == source + 2 * backward
            assert _actual(compiler, source, 2) == 1 + 2 * fraction + 4 * backward


def test_binary_complement_next_tick_reissues_marker_and_phase() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert [_actual(compiler, Fraction(6, 5), t) for t in range(4)] == [
        Fraction(6, 5),
        Fraction(14, 5),
        Fraction(18, 5),
        Fraction(6),
    ]
    assert [_actual(compiler, Fraction(4, 3), t) for t in range(4)] == [
        Fraction(4, 3),
        Fraction(8, 3),
        Fraction(4),
        Fraction(5),
    ]


def test_zero_padded_third_tick_and_width_guards() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for integer in range(1, 8):
        integer_scale = 2 ** integer.bit_length()
        for n in range(1, 6):
            base = 2**n
            # The original shorter padding is included only for integer one.
            pads = (1, 2) if integer == 1 else (integer.bit_length() + 1,)
            for padding in pads:
                denominator = base**2 * 2**padding - 1
                for prefix in range(1, base):
                    reflected = _reverse_width(prefix, n)
                    fraction = Fraction(prefix * base * 2**padding, denominator)
                    backward = Fraction(reflected, denominator)
                    h = 2 * prefix // base
                    remainder = 2 * prefix - h * base
                    assert fraction + integer_scale * backward < 1
                    assert (2 * fraction + 2 * integer_scale * backward) // 1 == h
                    reflected_second = (
                        Fraction(h * (denominator + 1), 2 * denominator)
                        + fraction / (2 * integer_scale)
                        + Fraction(_reverse_width(remainder, n), denominator)
                    )
                    width_scale = 2 ** (integer + h).bit_length()
                    source = integer + fraction
                    first = source + integer_scale * backward
                    second = integer + 2 * fraction + 2 * integer_scale * backward
                    assert _actual(compiler, source, 1) == first
                    assert _actual(compiler, source, 2) == second
                    assert (
                        _actual(compiler, source, 3)
                        == second + width_scale * reflected_second
                    )


def test_zero_padded_algebraic_prefixes_and_integer_exception() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert _actual(compiler, Fraction(1), 1) == 2
    for n in range(2, 8):
        base = 2**n
        prefixes = (isqrt(2 * base**2) - base, (base + isqrt(5 * base**2)) // 2 - base)
        for prefix in prefixes:
            assert 0 < prefix < base
            for padding in (1, 2):
                denominator = 2**padding * base**2 - 1
                fraction = Fraction(2**padding * base * prefix, denominator)
                assert Fraction(prefix, base) <= fraction < Fraction(prefix + 1, base)
                third = _actual(compiler, 1 + fraction, 3)
                h = (2 * prefix) // base
                slope = Fraction(5, 2) if h == 0 else Fraction(3)
                lower = 1 + 2 * h + slope * Fraction(prefix, base)
                assert lower <= third <= lower + Fraction(20, base)


def _period_reverse(value: Fraction) -> tuple[Fraction, int]:
    """Independently reverse the first-return binary period of a proper fraction."""
    remainder = value.numerator
    denominator = value.denominator
    digits: list[int] = []
    while True:
        digit, remainder = divmod(2 * remainder, denominator)
        digits.append(digit)
        if remainder == value.numerator:
            break
    reflected = 0
    for digit in reversed(digits):
        reflected = 2 * reflected + digit
    return Fraction(reflected, (1 << len(digits)) - 1), len(digits)


def _source_and_endpoints(
    whole: int, prefix: int, n: int
) -> tuple[Fraction, Fraction, Fraction, int, int]:
    m = whole.bit_length()
    base = 1 << m
    half = base // 2
    leading = whole - half
    k = n + m - 1
    denominator = (1 << (n + k)) - 1
    reflected = _reverse_width((leading << n) + prefix, k)
    word = (prefix << k) + (1 << k) - 1 - reflected
    assert 0 < word < denominator
    delta = 2 * (half - leading - 1 - _reverse_width(leading, m - 1))
    carry, numerator = divmod(denominator - word + delta, denominator)
    next_whole = 2 * base - whole - 1 + carry
    source = whole + Fraction(word, denominator)
    first = next_whole + Fraction(numerator, denominator)
    if numerator:
        second = first + Fraction(
            (1 << next_whole.bit_length()) * _reverse_width(numerator, n + k),
            denominator,
        )
        reduced, period_length = _period_reverse(Fraction(numerator, denominator))
        assert (n + k) % period_length == 0
        assert Fraction(_reverse_width(numerator, n + k), denominator) == reduced
    else:
        # An integer uses the separate physical integer owner.
        period_length = 0
        second = first + _reverse_width(next_whole, next_whole.bit_length())
    assert first == 2 * base - source + Fraction(delta, denominator)
    return source, first, second, delta, period_length


def test_complement_correction_matches_reduced_period_owner() -> None:
    compiler = NumberCompiler(shared_cache=False)
    reduced_period_seen = False
    positive_delta_seen = False
    negative_delta_seen = False
    for whole in range(1, 10):
        for n in range(1, 6):
            for prefix in range(1 << n):
                source, first, second, delta, length = _source_and_endpoints(
                    whole, prefix, n
                )
                reduced_period_seen |= 0 < length < 2 * n + whole.bit_length() - 1
                positive_delta_seen |= delta > 0
                negative_delta_seen |= delta < 0
                assert _actual(compiler, source, 1) == first
                assert _actual(compiler, source, 2) == second
    assert reduced_period_seen and positive_delta_seen and negative_delta_seen


def test_sqrt5_and_sqrt10_complement_sources() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for radicand, expected_delta in ((5, 2), (10, -2)):
        whole = isqrt(radicand)
        for n in (3, 5, 8):
            prefix = isqrt(radicand * (1 << (2 * n))) - (whole << n)
            source, first, second, delta, _ = _source_and_endpoints(whole, prefix, n)
            assert delta == expected_delta
            assert _actual(compiler, source, 1) == first
            assert _actual(compiler, source, 2) == second


def test_complement_source_authenticated_carry_prefix() -> None:
    """The ordered low-bit carry changes a finite source prefix, not a float."""
    for radicand, digits, delta, correction in (
        (5, 2, 2, Fraction(1, 4)),
        (10, 4, -2, Fraction(5, 16)),
    ):
        whole = isqrt(radicand)
        m = whole.bit_length()
        half = 1 << (m - 1)
        leading = whole - half
        for n in range(3, 16):
            k = n + m - 1
            prefix = isqrt(radicand * (1 << (2 * n))) - (whole << n)
            forward = (leading << n) + prefix
            reflected = _reverse_width(forward, k)
            low = reflected % (1 << digits)
            assert 0 <= low + delta < 1 << digits
            actual = Fraction(_reverse_width(reflected + delta, k) - forward, 1 << k)
            prefix_change = Fraction(
                _reverse_width(low + delta, digits) - _reverse_width(low, digits),
                1 << digits,
            )
            assert actual == prefix_change == correction


def test_marked_zero_third_tick_uses_limit_and_dyadic_boundary() -> None:
    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource

    compiler = NumberCompiler(shared_cache=False)
    for source in (Fraction(5, 4), Fraction(3, 2), Fraction(7, 4), Fraction(7, 5)):
        f = source - 1
        high = int(2 * f >= 1)
        limit = 3 * source if high else (5 * source - 3) / 2
        action = MarkedReverseAction(source, 2, BackwardSource.ZERO_PADDED, 3)
        start, count = -2, 12
        expected = tuple(
            (limit * 2**position).__floor__() % 2
            if position >= 0
            else (limit / 2**-position).__floor__() % 2
            for position in range(start, start + count)
        )
        assert (
            action.band(start, count, max_steps=3, max_state_bits=512, max_work=100_000)
            == expected
        )
        # Literal finite periodic sources approach from the specified padded side.
        n = 12
        scale = 2**n
        prefix = (f * scale).__floor__()
        approximant = 1 + Fraction(2 * scale * prefix, 2 * scale**2 - 1)
        assert abs(_actual(compiler, approximant, 3) - limit) < Fraction(1, 100)
    # A finite dyadic orbit is a different source from its marked lift.
    assert _actual(compiler, Fraction(3, 2), 3) == 9


def test_marked_third_tick_source_guards_and_quadratic_phase() -> None:
    import pytest

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource
    from number_compiler.arithmetic.fields.certified_real import golden_ratio
    from number_compiler.resources.budget_exhausted import BudgetExhausted
    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    options = dict(max_steps=3, max_state_bits=512, max_work=100_000)
    for seed, high in ((RootSeed(2, Fraction(2)), False), (golden_ratio(), True)):
        marked = MarkedReverseAction(seed, 2, BackwardSource.ZERO_PADDED, 3)
        action, shift = marked.resolved_action(0, 8, **options)
        assert (action.multiplier, action.addend, shift) == (
            (3, 0, 0) if high else (5, -3, -1)
        )
        with pytest.raises(BudgetExhausted):
            marked.band(0, 8, max_steps=2, max_state_bits=512, max_work=100_000)
        with pytest.raises(BudgetExhausted):
            marked.band(0, 8, max_steps=3, max_state_bits=512, max_work=1)
    with pytest.raises(ValueError):
        MarkedReverseAction(Fraction(3, 2), 2, BackwardSource.COMPLEMENT_REFLECTED, 3)


def test_marked_third_tick_native_is_opt_in() -> None:
    from unittest.mock import patch

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource

    state = MarkedReverseAction(Fraction(5, 4), 2, BackwardSource.ZERO_PADDED, 3)
    with (
        patch.dict(
            "os.environ", {"NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE": "0"}
        ),
        patch(
            "number_compiler.arithmetic.fields.signed_affine_binary_native.try_signed_affine_binary",
            side_effect=AssertionError("disabled native affine was entered"),
        ),
    ):
        assert state.band(0, 4, max_steps=3, max_state_bits=512, max_work=100_000) == (
            1,
            1,
            0,
            1,
        )


def test_marked_third_checked_source_phase_and_preflight() -> None:
    from unittest.mock import patch

    import pytest

    from number_compiler.arithmetic.fields import certified_real
    from number_compiler.arithmetic.fields.certified_real import (
        AffineRoot,
        golden_ratio,
        resolve_marked_binary_third,
    )
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    cases = (
        (Fraction(7, 5), False, (5, -3, -1)),
        (Fraction(3, 2), False, (3, 0, 0)),
        (Fraction(8, 5), False, (3, 0, 0)),
        (Fraction(2), True, (5, -3, -1)),
        (Fraction(9, 4), True, (3, 0, 0)),
        (Fraction(5, 2), True, (3, 0, 0)),
        (AffineRoot(1, 1, 2, 2), False, (5, -3, -1)),
        (golden_ratio(), False, (3, 0, 0)),
    )
    for source, radical, expected in cases:
        assert (
            resolve_marked_binary_third(
                source,
                0,
                8,
                max_state_bits=512,
                max_work=100_000,
                quadratic_radicand=radical,
            )
            == expected
        )
        with patch.object(
            certified_real, "_signed_binary_plan", return_value=(0, 0)
        ) as plan:
            assert (
                resolve_marked_binary_third(
                    source,
                    0,
                    8,
                    max_state_bits=512,
                    max_work=100_000,
                    quadratic_radicand=radical,
                )
                == expected
            )
            plan.assert_called_once_with(source, 1, 0, 0, 8, 512, 100_000, radical)
    with (
        patch.object(
            certified_real,
            "_signed_binary_plan",
            side_effect=BudgetExhausted("refused"),
        ) as plan,
        pytest.raises(BudgetExhausted),
    ):
        resolve_marked_binary_third(
            Fraction(3, 2), 0, 8, max_state_bits=512, max_work=1
        )
    assert plan.call_count == 1
    with pytest.raises(BudgetExhausted):
        resolve_marked_binary_third(
            Fraction(3, 2), 0, 8, max_state_bits=512, max_work=1
        )
    with pytest.raises(ValueError, match="1 < x < 2"):
        resolve_marked_binary_third(
            Fraction(2), 0, 8, max_state_bits=512, max_work=100_000
        )


def test_marked_band_binds_source_action_and_budget_once() -> None:
    from unittest.mock import patch

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource

    state = MarkedReverseAction(Fraction(5, 4), 2, BackwardSource.ZERO_PADDED, 3)
    assert not hasattr(state, "read_resolved_band")
    with patch.object(
        MarkedReverseAction,
        "source",
        autospec=True,
        side_effect=MarkedReverseAction.source,
    ) as source:
        actual = state.band(0, 8, max_steps=3, max_state_bits=512, max_work=100_000)
    assert source.call_count == 1
    assert actual == tuple(((Fraction(13, 8) * 2**i).__floor__()) % 2 for i in range(8))


def test_marked_third_cli_uses_checked_source_phase_and_refuses_before_read() -> None:
    import json
    from contextlib import redirect_stderr, redirect_stdout
    from io import StringIO
    from unittest.mock import patch

    from number_compiler.api.cli import main

    def invoke(seed: str, *extra: str) -> tuple[int, str]:
        output, errors = StringIO(), StringIO()
        with redirect_stdout(output), redirect_stderr(errors):
            try:
                status = main(
                    [
                        "reverse-add",
                        "--seed",
                        seed,
                        "--base",
                        "2",
                        "--nth",
                        "3",
                        "--backward-source",
                        "zero_padded",
                        "--spatial-band-start",
                        "0",
                        "--spatial-band-count",
                        "8",
                        "--format",
                        "json",
                        *extra,
                    ],
                    shared_cache=False,
                )
            except SystemExit as error:
                status = error.code if isinstance(error.code, int) else 2
        return status, output.getvalue() + errors.getvalue()

    for seed, coefficient, offset, denominator in (
        ("3/2", 3, 0, 1),
        ("sqrt(2)", 5, -3, 2),
        ("phi", 3, 0, 1),
    ):
        status, output = invoke(seed)
        assert status == 0
        band = json.loads(output)["info"]["spatial.digit-band"]
        assert (band["coefficient"], band["offset"], band.get("denominator", 1)) == (
            coefficient,
            offset,
            denominator,
        )
        assert len(band["digits"]) == 8
    with patch(
        "number_compiler.arithmetic.fields.certified_real._read_binary_band",
        side_effect=AssertionError("read must not run"),
    ):
        assert invoke("2")[0] == 2
        assert invoke("sqrt(2)", "--max-radix-work", "1")[0] == 2
        assert invoke("phi", "--max-steps", "2")[0] == 2


def test_marked_limits_are_checked_once_before_deferred_readout() -> None:
    from unittest.mock import patch

    import pytest

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource
    from number_compiler.arithmetic.fields import certified_real
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    low = BackwardSource.ZERO_PADDED
    reflected = BackwardSource.COMPLEMENT_REFLECTED
    for mode, tick, expected in (
        (low, 0, Fraction(5, 4)),
        (low, 1, Fraction(5, 4)),
        (low, 2, Fraction(3, 2)),
        (low, 3, Fraction(13, 8)),
        (reflected, 1, Fraction(11, 4)),
        (reflected, 2, Fraction(15, 4)),
    ):
        state = MarkedReverseAction(Fraction(5, 4), 2, mode, tick)
        with (
            patch.object(
                certified_real,
                "_signed_binary_plan",
                wraps=vars(certified_real)["_signed_binary_plan"],
            ) as plan,
            patch.object(
                certified_real,
                "_read_binary_band",
                wraps=vars(certified_real)["_read_binary_band"],
            ) as reader,
        ):
            _, _, read = state.resolve_band(
                -2, 9, max_steps=3, max_state_bits=33, max_work=596
            )
            reader.assert_not_called()
            assert read() == tuple(
                (expected * Fraction(2) ** i).__floor__() % 2 for i in range(-2, 7)
            )
            reader.assert_called_once()
            plan.assert_called_once()
            with pytest.raises(BudgetExhausted, match="work limit"):
                state.band(-2, 9, max_steps=3, max_state_bits=33, max_work=595)
            reader.assert_called_once()


def test_low_third_phase_checks_shifted_coordinate_even_for_zero_band() -> None:
    import pytest

    from number_compiler.api.marked_reverse import MarkedReverseAction
    from number_compiler.arithmetic.contracts.backward_source import BackwardSource
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    state = MarkedReverseAction(Fraction(5, 4), 2, BackwardSource.ZERO_PADDED, 3)
    start = 1 - (1 << 32)
    with pytest.raises(BudgetExhausted, match="coordinate"):
        state.resolve_band(start, 1, max_steps=3, max_state_bits=32, max_work=1000)
    assert state.band(start + 1, 1, max_steps=3, max_state_bits=32, max_work=1000) == (
        0,
    )

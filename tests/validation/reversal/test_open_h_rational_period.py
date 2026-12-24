"""Source-issued open period seam stays checked by the rational carry field."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.sequences.double_reverse import open_h_pair, rational


def _local_window(
    row: bytes, radix: int, factor: int, ports: bool
) -> tuple[bytes, bytes]:
    assert not ports
    return bytes(
        (
            factor * ((factor * b) % radix + (factor * a) // radix)
            + factor * ((factor * c) % radix + (factor * b) // radix) // radix
        )
        % radix
        for a, b, c in zip(row, row[1:], row[2:], strict=False)
    ), b""


@pytest.mark.parametrize(
    "radix,multiplier,values",
    [
        (6, 2, (Fraction(3, 5), Fraction(1, 10), Fraction(7, 10))),
        (6, 3, (Fraction(3, 5), Fraction(1, 10), Fraction(7, 10))),
        (10, 2, (Fraction(2, 3), Fraction(1, 6), Fraction(7, 6))),
        (10, 5, (Fraction(2, 3), Fraction(1, 6), Fraction(7, 6))),
        (14, 2, (Fraction(1, 3), Fraction(1, 6), Fraction(7, 6))),
    ],
)
def test_issued_seam_matches_field_without_second_remainder_traversal(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    values: tuple[Fraction, ...],
) -> None:
    action_calls: list[bytes] = []
    next_calls: list[int] = []
    original = rational._next  # pyright: ignore[reportPrivateUsage]

    def counted(remainder: int, denominator: int, base: int) -> tuple[int, int]:
        next_calls.append(remainder)
        return original(remainder, denominator, base)

    def action(row: bytes, base: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        action_calls.append(row)
        return _local_window(row, base, factor, ports)

    monkeypatch.setattr(rational, "_next", counted)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    for value in values:
        monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
        baseline = rational.radix_repeating_pair(value, radix, multiplier, 4096)
        count = len(next_calls)
        next_calls.clear()
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
        result = rational.radix_repeating_pair(value, radix, multiplier, 4096)
        assert result == baseline and len(next_calls) == count
        if (radix, multiplier) != (10, 2):
            assert len(action_calls[-1]) == count + 2
        if (radix, multiplier, value) == (6, 2, Fraction(3, 5)):
            assert action_calls[-1] == bytes((0, 3, 3))
            assert result == Fraction(1, 15)
        next_calls.clear()
    assert len(action_calls) == (0 if (radix, multiplier) == (10, 2) else len(values))


def test_period_native_mismatch_is_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    def bad(
        row: bytes, _radix: int, _multiplier: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return bytes([5] * (len(row) - 2)), b""

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=bad),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    with pytest.raises(ValueError, match="checked rational pair"):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)


@pytest.mark.parametrize(
    "family,seed",
    [
        (FamilyId.FIVE_REVERSE, Fraction(1, 6)),
        (FamilyId.TWO_REVERSE_SIX, Fraction(3, 5)),
        (FamilyId.THREE_REVERSE_SIX, Fraction(1, 10)),
        (FamilyId.TWO_REVERSE_FOURTEEN, Fraction(1, 6)),
    ],
)
def test_repeating_rational_real_api_and_cli(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    family: FamilyId,
    seed: Fraction,
) -> None:
    calls: list[bytes] = []

    def action(row: bytes, base: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        calls.append(row)
        return _local_window(row, base, factor, ports)

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = compiler.nth_rational_reverse(seed, 2, family)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    assert compiler.nth_rational_reverse(seed, 2, family) == baseline
    assert (
        main([family.value, "--seed", str(seed), "--nth", "2"], shared_cache=False) == 0
    )
    assert capsys.readouterr().out.strip() == str(baseline)
    assert len(calls) == 2


def test_decimal_double_reverse_keeps_existing_repeating_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(
        open_h_pair, "reflected_multiply_module", lambda: pytest.fail("wrong owner")
    )
    assert NumberCompiler(shared_cache=False).nth_rational_reverse(
        Fraction(1, 7), 2, FamilyId.DOUBLE_REVERSE
    ) == Fraction(37, 65)


def test_period_missing_native_and_cap_fallback_preserve_field(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", lambda: None)
    assert rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096) == baseline
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: pytest.fail("cap must refuse first"),
    )
    with pytest.raises(BudgetExhausted):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 2)


def test_repeating_max_digit_endpoint_declines_to_checked_field() -> None:
    from number_compiler.arithmetic.carry.ordered_radix_response import (
        OrderedRadixResponse,
    )
    from number_compiler.sequences.double_reverse.radix_period_h import (
        checked_open_period_response,
    )

    def action(
        _row: bytes, _radix: int, _multiplier: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return b"\x05", b""

    assert (
        checked_open_period_response(
            bytearray((0, 5)),
            0,
            1,
            5,
            5,
            Fraction(1),
            OrderedRadixResponse(6, 2),
            action,
            4096,
        )
        is None
    )


def test_open_field_normalizes_once_and_checks_intermediate_cap(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    value = Fraction(3, 5)

    def no_fraction(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("checked field constructed an intermediate Fraction")

    monkeypatch.setattr(rational, "Fraction", no_fraction)
    assert rational._checked_open_field_ratio(value, 6, 2, 1, 5, 5) == (1, 15)  # pyright: ignore[reportPrivateUsage]
    # Final 1/15 fits four bits, but its right intermediate 1/30 does not.
    with pytest.raises(BudgetExhausted, match="state"):
        rational._checked_open_field_ratio(value, 6, 2, 1, 5, 4)  # pyright: ignore[reportPrivateUsage]


def test_intermediate_field_refusal_precedes_open_kernel(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    def no_native(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("kernel ran before the checked right-state cap")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=no_native),
    )
    with pytest.raises(BudgetExhausted, match="state"):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4)


def test_period_wrap_tamper_is_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.arithmetic.carry.ordered_radix_response import (
        OrderedRadixResponse,
    )

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=_local_window),
    )
    original = OrderedRadixResponse.open_window

    def altered(self: OrderedRadixResponse, digits: bytes | bytearray) -> bytearray:
        result = original(self, digits)
        result[0] = (result[0] + 1) % self.radix
        return result

    monkeypatch.setattr(OrderedRadixResponse, "open_window", altered)
    with pytest.raises(ValueError, match="checked rational pair"):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)


def test_open_period_uses_one_source_traversal_and_checked_integer_field(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = Fraction(1, 257)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(seed, 6, 2, 4096)
    original_next = rational._next  # pyright: ignore[reportPrivateUsage]
    original_cap = rational._fraction_cap  # pyright: ignore[reportPrivateUsage]
    calls = {"source": 0, "fraction_cap": 0, "native": 0}

    def source(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        calls["source"] += 1
        return original_next(remainder, denominator, radix)

    def cap(value: Fraction, bits: int) -> None:
        calls["fraction_cap"] += 1
        original_cap(value, bits)

    def action(row: bytes, radix: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        calls["native"] += 1
        return _local_window(row, radix, factor, ports)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(rational, "_next", source)
    monkeypatch.setattr(rational, "_fraction_cap", cap)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
    assert calls == {"source": 256, "fraction_cap": 1, "native": 1}


def test_checked_field_allocation_envelope_before_products(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = Fraction(3, 5)
    # Source-bit accounting itself cannot invoke the allocating field helper.
    bound = rational._open_field_intermediate_bits(seed, 6, 2, 1, 5)  # pyright: ignore[reportPrivateUsage]
    assert bound > 0
    from math import gcd as original_gcd

    def no_gcd(*_args: object) -> int:
        raise AssertionError("field normalization started before admission")

    monkeypatch.setattr(rational, "_OPEN_FIELD_INTERMEDIATE_BITS", bound - 1)
    monkeypatch.setattr(rational, "gcd", no_gcd)
    assert rational._checked_open_field_ratio(seed, 6, 2, 1, 5, 4096) is None  # pyright: ignore[reportPrivateUsage]
    monkeypatch.setattr(rational, "gcd", original_gcd)
    monkeypatch.setattr(rational, "_OPEN_FIELD_INTERMEDIATE_BITS", bound)
    assert rational._checked_open_field_ratio(seed, 6, 2, 1, 5, 4096) == (1, 15)  # pyright: ignore[reportPrivateUsage]


def test_oversized_new_field_falls_back_to_existing_native_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = Fraction(3, 5)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(seed, 6, 2, 4096)
    calls = 0

    def action(row: bytes, radix: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        nonlocal calls
        calls += 1
        return _local_window(row, radix, factor, ports)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(rational, "_OPEN_FIELD_INTERMEDIATE_BITS", 0)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=action),
    )
    assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
    assert calls == 1


def test_oversized_field_preserves_native_tamper_rejection(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def bad(
        row: bytes, _radix: int, _multiplier: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return bytes([5] * (len(row) - 2)), b""

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(rational, "_OPEN_FIELD_INTERMEDIATE_BITS", 0)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=bad),
    )
    with pytest.raises(ValueError, match="checked rational pair"):
        rational.radix_repeating_pair(Fraction(3, 5), 6, 2, 4096)


@pytest.mark.parametrize("bits", (1, 8, 127, 511, 1024))
def test_checked_field_bound_covers_its_integer_expressions(bits: int) -> None:
    from math import gcd

    value = Fraction((1 << bits) - 1, (1 << bits) - 3 if bits > 2 else 1)
    radix, multiplier = 14, 2
    carry_num, scale = (1 << bits) - 1, (1 << bits) + 1
    bound = rational._open_field_intermediate_bits(  # pyright: ignore[reportPrivateUsage]
        value, radix, multiplier, carry_num, scale
    )
    left = multiplier * value.numerator * radix * scale
    right = (radix * radix - 1) * carry_num * value.denominator
    numerator = left - right
    denominator = value.denominator * radix * scale
    factor = gcd(numerator, denominator)
    right_num, right_den = numerator // factor, denominator // factor
    pair_num = multiplier * right_num
    factor = gcd(pair_num, right_den)
    pair_num, pair_den = pair_num // factor, right_den // factor
    identity_left = pair_num * radix * scale * value.denominator
    identity_right = pair_den * (
        multiplier * multiplier * radix * scale * value.numerator
        - multiplier * (radix * radix - 1) * carry_num * value.denominator
    )
    assert (
        max(
            item.bit_length()
            for item in (
                left,
                right,
                numerator,
                denominator,
                right_num,
                right_den,
                pair_num,
                pair_den,
                identity_left,
                identity_right,
            )
        )
        <= bound
    )

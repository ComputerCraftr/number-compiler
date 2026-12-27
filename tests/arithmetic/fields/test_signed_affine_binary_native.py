"""Native signed floors are checked against their exact source bracket."""

from fractions import Fraction
from math import isqrt
from types import SimpleNamespace

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.fields import certified_real
from number_compiler.arithmetic.fields.certified_real import golden_ratio
from number_compiler.resources.budget_exhausted import BudgetExhausted


def packet_for_negative(source: Fraction, root: bool) -> tuple[object, ...]:
    places = 7
    scale = 1 << places
    numerator = source.numerator * scale * (scale if root else 1)
    if root:
        floor = isqrt(numerator // source.denominator)
        exact = floor * floor * source.denominator == numerator
    else:
        floor, remainder = divmod(numerator, source.denominator)
        exact = remainder == 0
    value = 4 * scale - floor - int(not exact)
    digits = bytes((value >> (places - position)) & 1 for position in range(-2, 8))
    return (
        floor,
        int(exact),
        digits,
        places if root else 0,
        places if root else 0,
        14 * places if root else 0,
        4 if root else 0,
        1,
        0,
    )


@pytest.mark.parametrize(
    "source,root",
    ((Fraction(3, 2), False), (Fraction(9, 4), True), (Fraction(2), True)),
)
def test_checked_native_negative_floor_without_python_root(
    source: Fraction, root: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    expected = certified_real.signed_affine_binary_band(
        source,
        -1,
        4,
        -2,
        10,
        max_state_bits=1024,
        max_work=100_000,
        quadratic_radicand=root,
    )
    packet = packet_for_negative(source, root)
    calls: list[int] = []

    def action(*_args: int) -> tuple[object, ...]:
        calls.append(1)
        return packet

    def forbidden(_value: int) -> int:
        raise AssertionError("native floor repeated Python isqrt")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE", "1")
    monkeypatch.setattr(
        kernels,
        "reflected_multiply_module",
        lambda: SimpleNamespace(signed_affine_binary=action),
    )
    monkeypatch.setattr(certified_real, "isqrt", forbidden)
    assert (
        certified_real.signed_affine_binary_band(
            source,
            -1,
            4,
            -2,
            10,
            max_state_bits=1024,
            max_work=100_000,
            quadratic_radicand=root,
        )
        == expected
    )
    assert calls == [1]


@pytest.mark.parametrize("field", range(10))
def test_forged_native_packet_is_rejected(
    field: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = Fraction(9, 4)
    packet = list(packet_for_negative(source, True))
    if field == 2:
        payload = packet[2]
        assert type(payload) is bytes
        digits = bytearray(payload)
        digits[0] ^= 1
        packet[2] = bytes(digits)
    elif field == 9:
        packet[0] = 1 << 10_000
    else:
        value = packet[field]
        assert type(value) is int
        packet[field] = value + 1
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE", "1")

    def tampered(*_args: int) -> tuple[object, ...]:
        return tuple(packet)

    monkeypatch.setattr(
        kernels,
        "reflected_multiply_module",
        lambda: SimpleNamespace(signed_affine_binary=tampered),
    )
    with pytest.raises(ValueError, match="native signed binary"):
        certified_real.signed_affine_binary_band(
            source,
            -1,
            4,
            -2,
            10,
            max_state_bits=1024,
            max_work=100_000,
            quadratic_radicand=True,
        )


def test_native_eligibility_and_preflight_keep_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = golden_ratio()
    expected = certified_real.signed_affine_binary_band(
        source, 1, 0, 100, 8, max_state_bits=1024, max_work=100_000
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE", "1")

    def forbidden() -> None:
        raise AssertionError("unsupported or unfunded query reached backend")

    monkeypatch.setattr(kernels, "reflected_multiply_module", forbidden)
    assert (
        certified_real.signed_affine_binary_band(
            source, 1, 0, 100, 8, max_state_bits=1024, max_work=100_000
        )
        == expected
    )
    with pytest.raises(BudgetExhausted):
        certified_real.signed_affine_binary_band(
            source, 1, 0, 0, 8, max_state_bits=1024, max_work=1
        )


@pytest.mark.parametrize(
    "source,coefficient,offset,start",
    (
        (Fraction(5, 4), 5, -3, -3),
        (Fraction(3, 2), 3, 0, -2),
        (Fraction(19, 10), 5, -3, -3),
    ),
)
def test_native_marked_affine_checks_exact_packet_and_digits(
    source: Fraction,
    coefficient: int,
    offset: int,
    start: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    count = 10
    places = max(0, start + count - 1)
    magnitude = coefficient << places
    floor, remainder = divmod(source.numerator * magnitude, source.denominator)
    value = floor + (offset << places)
    digits = bytes(
        (value >> (places - position)) & 1 for position in range(start, start + count)
    )
    packet = (floor, int(remainder == 0), digits, 0, 0, 0, 0, 1, 0)
    calls: list[tuple[int, ...]] = []

    def action(*args: int) -> tuple[object, ...]:
        calls.append(args)
        return packet

    expected = certified_real.signed_affine_binary_band(
        source, coefficient, offset, start, count, max_state_bits=512, max_work=100_000
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE", "1")
    monkeypatch.setattr(
        kernels,
        "reflected_multiply_module",
        lambda: SimpleNamespace(signed_affine_binary=action),
    )
    assert (
        certified_real.signed_affine_binary_band(
            source,
            coefficient,
            offset,
            start,
            count,
            max_state_bits=512,
            max_work=100_000,
        )
        == expected
    )
    assert len(calls) == 1 and calls[0][5:9] == (coefficient, offset, start, count)
    forged = list(packet)
    forged[0] = floor + 1

    def altered(*_args: int) -> tuple[object, ...]:
        return tuple(forged)

    monkeypatch.setattr(
        kernels,
        "reflected_multiply_module",
        lambda: SimpleNamespace(signed_affine_binary=altered),
    )
    with pytest.raises(ValueError, match="native signed binary"):
        certified_real.signed_affine_binary_band(
            source,
            coefficient,
            offset,
            start,
            count,
            max_state_bits=512,
            max_work=100_000,
        )

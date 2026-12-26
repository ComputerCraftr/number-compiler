"""Exact square-root native query proposals retain independent verification."""

from collections.abc import Callable
from fractions import Fraction
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler, kernels
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_native_query
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    check_fixed_marker_witness,
)
from tests.support.xor_query import assert_checked_query, flipped_first_output


def _packet_fields(kernel: Callable[..., object], *args: object) -> list[object]:
    packet = kernel(*args)
    assert type(packet) is tuple
    return list(cast(tuple[object, ...], packet))


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radicand", "multiplier", "work"),
    (
        (Fraction(2), 2, (0, 0, 0, 1, 1, 1)),
        (Fraction(2), 3, (0, 0, 0, 1, 1, 1)),
        (Fraction(8), 2, (0, 0, 0, 2, 1, 1)),
        (Fraction(8), 3, (0, 0, 0, 2, 1, 1)),
        (Fraction(2, 9), 2, (0, 0, 0, 1, 3, 1)),
        (Fraction(2, 3), 2, (0, 0, 0, 1, 1, 1)),
        (Fraction(11, 5), 2, (0, 0, 0, 3, 2, 1)),
    ),
)
def test_root_query_uses_one_checked_native_entry(
    radicand: Fraction,
    multiplier: int,
    work: tuple[int, ...],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = RootSeed(2, radicand)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)
    packets: list[object] = []

    def counted(*args: object) -> object:
        packet: object = kernel(*args)
        packets.append(packet)
        return packet

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_root_query_action=counted),
    )
    with patch.object(
        fixed_marker_native_query,
        "check_fixed_marker_witness",
        wraps=check_fixed_marker_witness,
    ) as checked:
        actual = (
            NumberCompiler(shared_cache=False)
            .xor_real(source, multiplier)
            .high_support()
        )
    assert_checked_query(actual, expected, packets, checked.call_count)
    packet = packets[0]
    assert type(packet) is tuple
    fields = cast(tuple[object, ...], packet)
    source_digits, trials = fields[2], fields[13]
    assert type(source_digits) is int and source_digits <= 32
    assert fields[6:12] == work and fields[12] == 32
    assert type(trials) is int and 32 <= trials <= 256
    assert fields[14] == 8 * 32 + 6 * trials
    assert fields[15] == (8 if radicand.denominator in (1, 9) else 12)
    if radicand in (2, 8):
        assert fields[3] == 5


@pytest.mark.requires_native
def test_root_query_rejects_forged_checked_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)

    def forged(*args: object) -> object:
        fields = _packet_fields(kernel, *args)
        bands = list(cast(tuple[tuple[object, ...], ...], fields[0]))
        high = list(bands[1])
        high[5] = flipped_first_output(high[5])
        bands[1] = tuple(high)
        fields[0] = tuple(bands)
        return tuple(fields)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_root_query_action=forged),
    )
    with pytest.raises(ValueError, match="output mismatch"):
        NumberCompiler(shared_cache=False).xor_real(
            RootSeed(2, Fraction(2)), 2
        ).high_support()


@pytest.mark.requires_native
def test_root_kernel_refuses_untrusted_callable() -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)

    def forged_isqrt(value: int) -> int:
        return value

    assert kernel(2, 1, 16, 24, 512, 2, forged_isqrt) is None
    assert kernel(2, 1, 16, 24, 512, 2, abs) is None


def test_root_query_rejects_unsupported_before_resolver(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("unexpected native lookup")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    assert (
        fixed_marker_native_query.root_query(
            RootSeed(3, Fraction(2)), 2, 16, 24, 256, 30000, 512
        )
        is None
    )
    assert (
        fixed_marker_native_query.root_query(
            RootSeed(2, Fraction(2)), 2, 16, 24, 255, 30000, 512
        )
        is None
    )


def test_root_query_declines_changed_isqrt_before_lookup(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import radix_window

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")

    def forged_isqrt(value: int) -> int:
        return value

    monkeypatch.setattr(radix_window, "isqrt", forged_isqrt)

    def forbidden() -> None:
        raise AssertionError("unexpected native lookup")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    assert (
        fixed_marker_native_query.root_query(
            RootSeed(2, Fraction(2)), 2, 16, 24, 256, 30000, 512
        )
        is None
    )


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("index", "message"),
    (
        (5, "whole root anchor"),
        (9, "numerator root anchor"),
        (10, "denominator root anchor"),
        (11, "division count"),
        (12, "limb work"),
        (13, "limb work"),
        (14, "limb work"),
        (15, "root acquisition count"),
    ),
)
def test_root_anchor_tampering_is_rejected_before_checks(
    index: int, message: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)

    def forged(*args: object) -> object:
        fields = _packet_fields(kernel, *args)
        value = fields[index]
        assert type(value) is int
        fields[index] = value + 1
        return tuple(fields)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_root_query_action=forged),
    )
    with patch.object(
        fixed_marker_native_query,
        "check_fixed_marker_witness",
        wraps=check_fixed_marker_witness,
    ) as checked:
        with pytest.raises(ValueError, match=message):
            NumberCompiler(shared_cache=False).xor_real(
                RootSeed(2, Fraction(2)), 2
            ).high_support()
    assert checked.call_count == 0


@pytest.mark.requires_native
@pytest.mark.parametrize(
    "limits",
    (
        {"max_work": 1},
        {"max_tail_digits": 1},
        {"max_state_bits": 12},
    ),
)
def test_root_reuse_preserves_first_refusal(
    limits: dict[str, int], monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    source = RootSeed(2, Fraction(2))
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", raising=False)
    with pytest.raises(BudgetExhausted) as reference:
        NumberCompiler(shared_cache=False).xor_real(source, 2, **limits).high_support()
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    with pytest.raises(BudgetExhausted) as actual:
        NumberCompiler(shared_cache=False).xor_real(source, 2, **limits).high_support()
    assert str(actual.value) == str(reference.value)


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("high", "fraction", "digits"), ((1, 1, 8), (8, 8, 16), (16, 24, 32))
)
def test_native_root_refines_only_the_demanded_prefix(
    high: int, fraction: int, digits: int
) -> None:
    from math import isqrt

    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)
    packet: object = kernel(2, 1, high, fraction, 128, 2, isqrt)
    assert type(packet) is tuple
    fields = cast(tuple[object, ...], packet)
    assert fields[2] == fields[12] == digits
    assert fields[6:9] == (0, 0, 0)
    assert fields[15] == 8
    assert type(fields[13]) is int and type(fields[14]) is int
    assert digits <= fields[13] <= 8 * digits
    assert fields[14] == 8 * digits + 6 * fields[13]
    bands = cast(tuple[tuple[object, ...], ...], fields[0])
    for band in bands:
        prefix = cast(bytes, band[0])
        value = 1
        for digit in prefix:
            value = 8 * value + digit
        assert value == isqrt(2 << (6 * len(prefix)))

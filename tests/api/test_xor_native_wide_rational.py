"""Source-bound nonzero-marker native XOR rational query controls."""

from fractions import Fraction
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler, kernels
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8 import fixed_marker_native_query
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    check_fixed_marker_witness,
)
from number_compiler.sequences.xor_rev8.fixed_marker_source import marker_whole_digits
from tests.support.xor_query import assert_checked_query


@pytest.mark.requires_native
@pytest.mark.parametrize("source", (Fraction(8, 7), Fraction(862, 7)))
@pytest.mark.parametrize("multiplier", (2, 3))
def test_nonzero_marker_one_native_query_and_independent_checks(
    source: Fraction, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)
    packets: list[object] = []

    def counted(*args: int) -> object:
        packet: object = kernel(*args)
        packets.append(packet)
        return packet

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=counted),
    )
    with patch.object(
        fixed_marker_native_query,
        "check_fixed_marker_witness",
        wraps=check_fixed_marker_witness,
    ) as checker:
        actual = (
            NumberCompiler(shared_cache=False)
            .xor_real(source, multiplier)
            .high_support()
        )
    assert_checked_query(actual, expected, packets, checker.call_count)
    packet = packets[0]
    assert type(packet) is tuple
    fields = cast(tuple[object, ...], packet)
    assert len(fields) == 6
    # Both reduced sevenths repeat, so no digit can use the terminating shortcut.
    assert fields[5] == fields[2]
    digits = fields[2]
    assert type(digits) is int and 1 <= digits <= 32 and fields[3] == 5


@pytest.mark.requires_native
def test_nonzero_marker_rejects_forged_integer_before_negative_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)

    def forged(*args: int) -> object:
        packet = kernel(*args)
        assert type(packet) is tuple
        fields = list(cast(tuple[object, ...], packet))
        assert type(fields[4]) is int
        fields[4] ^= 1
        return tuple(fields)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=forged),
    )
    with patch.object(
        fixed_marker_native_query,
        "check_fixed_marker_witness",
        wraps=check_fixed_marker_witness,
    ) as checker:
        with pytest.raises(ValueError, match="integer projection"):
            NumberCompiler(shared_cache=False).xor_real(
                Fraction(8, 7), 2
            ).high_support()
    assert checker.call_count == 2


@pytest.mark.parametrize("multiplier", (2, 3))
def test_nonzero_marker_tight_source_budget_refuses_before_native(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("tight state budget reached native")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).xor_real(
            Fraction(862, 7), multiplier, max_state_bits=8
        ).high_support()


def test_whole_marker_zero_and_negative_guard() -> None:
    assert marker_whole_digits(0) == ()
    assert marker_whole_digits(123) == (3, 7, 1)
    with pytest.raises(ValueError, match="nonnegative integer"):
        marker_whole_digits(-1)


@pytest.mark.parametrize("source", (Fraction(8, 7), Fraction(862, 7)))
@pytest.mark.parametrize("multiplier", (2, 3))
def test_nonzero_marker_tight_work_boundary_matches_fallback(
    source: Fraction, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def read(work: int) -> object:
        return (
            NumberCompiler(shared_cache=False)
            .xor_real(source, multiplier, max_work=work)
            .high_support()
        )

    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    low, high = 1, 40_169
    while high - low > 1:
        middle = (low + high) // 2
        try:
            read(middle)
        except BudgetExhausted:
            low = middle
        else:
            high = middle
    expected = read(high)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("tight work budget reached native resolution")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(BudgetExhausted):
        read(high - 1)
    assert read(high) == expected

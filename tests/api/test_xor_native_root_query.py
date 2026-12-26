"""Exact square-root native query proposals retain independent verification."""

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


@pytest.mark.requires_native
@pytest.mark.parametrize("radicand", (2, 8))
@pytest.mark.parametrize("multiplier", (2, 3))
def test_root_query_uses_one_checked_native_entry(
    radicand: int, multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = RootSeed(2, Fraction(radicand))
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
    assert packet[2] <= 32 and packet[3] == 5 and packet[6:] == (6, 3, 3)


@pytest.mark.requires_native
def test_root_query_rejects_forged_checked_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_root_query_action", None)
    assert callable(kernel)

    def forged(*args: object) -> object:
        packet: object = kernel(*args)
        assert type(packet) is tuple
        fields = list(cast(tuple[object, ...], packet))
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

"""Exact source and refusal controls for bounded native affine XOR queries."""

from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    EOffset,
    golden_ratio,
)
from number_compiler.kernels import octal_word_module
from number_compiler.sequences.xor_rev8 import fixed_marker_native_query
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    check_fixed_marker_witness,
)


@pytest.mark.requires_native
@pytest.mark.parametrize("multiplier", (2, 3))
def test_affine_query_matches_existing_source_and_overlap(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    module = octal_word_module()
    assert callable(getattr(module, "xor_affine_query_action", None))
    source = golden_ratio()
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    original = check_fixed_marker_witness
    with patch.object(
        fixed_marker_native_query, "check_fixed_marker_witness", wraps=original
    ) as checked:
        value = NumberCompiler(shared_cache=False).xor_real(source, multiplier)
        observed = value.high_support()
    assert observed == expected
    assert checked.call_count == 3
    assert tuple(value.digit(-i) for i in range(1, 9)) == observed.fractional_msd[:8]


def test_affine_query_refuses_unadmitted_sources_before_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler import kernels

    def forbidden() -> None:
        raise AssertionError("unadmitted source resolved the native backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    for source, bits, work, tail in (
        (AffineRoot(1, 2, 5, 2), 4096, 100_000, 512),
        (EOffset(), 4096, 100_000, 512),
        (golden_ratio(), 255, 100_000, 512),
        (golden_ratio(), 4096, 99_999, 512),
        (golden_ratio(), 4096, 100_000, 7),
    ):
        assert (
            fixed_marker_native_query.affine_query(source, 2, 8, 24, bits, work, tail)
            is None
        )


@pytest.mark.requires_native
@pytest.mark.parametrize("corruption", ("source", "charge"))
def test_affine_query_rejects_changed_witness_and_charge(
    corruption: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler import kernels

    module = octal_word_module()
    kernel = getattr(module, "xor_affine_query_action", None)
    assert callable(kernel)

    def mutable_fields(value: object) -> list[object]:
        assert type(value) is tuple
        return list(cast(tuple[object, ...], value))

    def changed(*args: int) -> object:
        packet = mutable_fields(kernel(*args))
        bands = mutable_fields(packet[0])
        first = mutable_fields(bands[0])
        if corruption == "source":
            assert isinstance(first[0], bytes)
            digits = bytearray(first[0])
            digits[0] ^= 1
            first[0] = bytes(digits)
        else:
            assert type(first[7]) is int
            first[7] += 1
        bands[0] = tuple(first)
        packet[0] = tuple(bands)
        return tuple(packet)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_affine_query_action=changed),
    )
    with pytest.raises(ValueError, match="(?:prefix mismatch|issuer charge differs)"):
        fixed_marker_native_query.affine_query(
            golden_ratio(), 2, 8, 24, 4096, 1_000_000, 512
        )

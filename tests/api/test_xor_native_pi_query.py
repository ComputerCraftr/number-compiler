"""The native pi proposal remains demand-bound and independently checked."""

from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler, kernels
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import certified_scaled_floor
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8 import fixed_marker_check as check_owner
from number_compiler.sequences.xor_rev8 import fixed_marker_native_query
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    check_fixed_marker_witness,
)
from tests.support.xor_query import assert_checked_query, flipped_first_output


@pytest.mark.requires_native
@pytest.mark.parametrize("multiplier", [2, 3])
def test_pi_native_entry_is_exact_and_checked(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = PiOffset(120)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
    kernel = getattr(kernels.octal_word_module(), "xor_pi_query_action", None)
    assert callable(kernel)
    packets: list[object] = []

    def counted(*args: object) -> object:
        packet: object = kernel(*args)
        packets.append(packet)
        return packet

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_pi_query_action=counted),
    )
    with (
        patch.object(
            fixed_marker_native_query,
            "check_fixed_marker_witness",
            wraps=check_fixed_marker_witness,
        ) as checked,
        patch.object(
            check_owner, "certified_scaled_floor", wraps=certified_scaled_floor
        ) as floor,
    ):
        actual = (
            NumberCompiler(shared_cache=False)
            .xor_real(source, multiplier)
            .high_support()
        )
    assert_checked_query(actual, expected, packets, checked.call_count)
    assert sorted(call.args[1] for call in floor.call_args_list) == [0, 8, 16, 32]
    fields = cast(tuple[object, ...], packets[0])
    assert fields[2] == 32 and fields[6] == 4
    divisions, chunks = fields[7:9]
    assert type(divisions) is int and 1 <= divisions <= 10_000
    assert type(chunks) is int and chunks == 6 * divisions


@pytest.mark.requires_native
def test_pi_native_witness_tamper_is_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    kernel = getattr(kernels.octal_word_module(), "xor_pi_query_action", None)
    assert callable(kernel)

    def forged(*args: object) -> object:
        packet = kernel(*args)
        assert type(packet) is tuple
        fields = list(cast(tuple[object, ...], packet))
        bands = list(cast(tuple[object, ...], fields[0]))
        first = list(cast(tuple[object, ...], bands[0]))
        first[5] = flipped_first_output(first[5])
        bands[0] = tuple(first)
        fields[0] = tuple(bands)
        return tuple(fields)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_pi_query_action=forged),
    )
    with pytest.raises(ValueError):
        NumberCompiler(shared_cache=False).xor_real(PiOffset(120), 2).high_support()


def test_pi_early_refusal_never_probes_native(monkeypatch: pytest.MonkeyPatch) -> None:
    def forbidden() -> None:
        raise AssertionError("native lookup before tail admission")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY", "1")
    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(BudgetExhausted, match="lower carry is ambiguous"):
        NumberCompiler(shared_cache=False).xor_real(
            PiOffset(1), 2, max_tail_digits=1
        ).high_support()

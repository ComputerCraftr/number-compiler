"""The bounded native rational query remains a checked, opt-in proposal."""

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


@pytest.mark.requires_native
@pytest.mark.parametrize("source", (Fraction(1, 3), Fraction(1, 7), Fraction(5, 19)))
def test_rational_query_real_native_one_crossing(
    source: Fraction, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = NumberCompiler(shared_cache=False).xor_real(source, 2).high_support()
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)
    calls: list[tuple[int, ...]] = []
    packets: list[object] = []

    def counted(*args: int) -> object:
        calls.append(args)
        packet: object = kernel(*args)
        packets.append(packet)
        return packet

    checks = check_fixed_marker_witness
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    with (
        patch.object(
            kernels,
            "octal_word_module",
            return_value=SimpleNamespace(xor_rational_query_action=counted),
        ),
        patch.object(
            fixed_marker_native_query, "check_fixed_marker_witness", wraps=checks
        ) as checked,
    ):
        actual = NumberCompiler(shared_cache=False).xor_real(source, 2).high_support()
    assert actual == expected and len(calls) == 1 and checked.call_count == 3
    packet = packets[0]
    assert type(packet) is tuple and packet[2] <= 32 and packet[3] == 4


@pytest.mark.requires_native
def test_native_rational_query_rejects_forged_high_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)

    def forged(*args: int) -> object:
        packet = kernel(*args)
        assert type(packet) is tuple
        raw, limit, digits, actions = cast(tuple[object, ...], packet)
        bands = cast(tuple[tuple[object, ...], ...], raw)
        high = list(bands[1])
        output = high[5]
        assert type(output) is bytes
        high[5] = bytes((output[0] ^ 1,)) + output[1:]
        return ((bands[0], tuple(high), bands[2]), limit, digits, actions)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=forged),
    )
    with pytest.raises(ValueError, match="output mismatch"):
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 7), 2).high_support()


def test_rational_query_rejects_untrusted_geometry_and_low_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def malformed(*args: int) -> tuple[()]:
        return ()

    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=malformed),
    )
    with pytest.raises(ValueError, match="packet"):
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 7), 2).high_support()
    with pytest.raises(BudgetExhausted):
        NumberCompiler(shared_cache=False).xor_real(
            Fraction(1, 7), 2, max_work=1
        ).high_support()


def test_optional_octal_resolver_rejects_nested_import_failure() -> None:
    missing = ModuleNotFoundError(
        "missing optional kernel", name="number_compiler.kernels._reverse_quotients"
    )
    nested = ModuleNotFoundError("missing nested dependency", name="other_dependency")
    with patch.object(kernels, "import_module", side_effect=missing):
        assert kernels.octal_word_module() is None
    with patch.object(kernels, "import_module", side_effect=nested):
        with pytest.raises(ModuleNotFoundError, match="nested dependency"):
            kernels.octal_word_module()


def test_rational_cli_does_not_import_spatial_grammar(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import subprocess
    import sys

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    code = (
        "import sys; from number_compiler.api.cli import main; "
        "assert main(['xor2rev8','--seed','1/7','--nth','2','--format','json']) == 0; "
        "assert 'number_compiler.arithmetic.carry.octal_spatial_action' not in sys.modules"
    )
    subprocess.run(
        [sys.executable, "-B", "-c", code], check=True, capture_output=True, timeout=30
    )

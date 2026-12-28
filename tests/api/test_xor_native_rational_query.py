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
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    rational_native_query_admitted,
)
from tests.support.xor_query import flipped_first_output


@pytest.mark.parametrize(
    "source,multiplier,high,fraction,bits,work,admitted",
    (
        (Fraction(1, 255), 2, 20, 24, 128, 10000, True),
        (Fraction(1, 256), 2, 20, 24, 128, 10000, False),
        (Fraction(1, 3), 3, 16, 24, 128, 10000, False),
        (Fraction(65536, 7), 2, 16, 24, 128, 10000, False),
        (Fraction(1, 7), 2, 21, 24, 128, 10000, False),
        (Fraction(1, 7), 2, 20, 25, 128, 10000, False),
        (Fraction(1, 7), 2, 20, 24, 127, 10000, False),
        (Fraction(1, 7), 2, 20, 24, 128, 9999, False),
    ),
)
def test_rational_native_admission_is_the_bounded_issuer_domain(
    source: Fraction,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    admitted: bool,
) -> None:
    assert (
        rational_native_query_admitted(source, multiplier, high, fraction, bits, work)
        is admitted
    )


@pytest.mark.parametrize(
    "source,high,max_work",
    (
        (Fraction(1, 257), 16, 1_000_000),
        (Fraction(1, 7), 21, 1_000_000),
        (Fraction(1, 7), 16, 40_100),
    ),
)
def test_rational_miss_skips_backend_resolution(
    source: Fraction, high: int, max_work: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    value = NumberCompiler(shared_cache=False).xor_real(source, 2, max_work=max_work)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = value.high_support(high_scan=high)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    with patch.object(
        kernels,
        "octal_word_module",
        side_effect=AssertionError("unexpected native lookup"),
    ):
        assert value.high_support(high_scan=high) == expected


def test_rational_missing_backend_keeps_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    value = NumberCompiler(shared_cache=False).xor_real(Fraction(1, 7), 2)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = value.high_support()
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")
    with patch.object(kernels, "octal_word_module", return_value=None) as lookup:
        assert value.high_support() == expected
    assert lookup.call_count == 1


def test_rational_backend_can_change_between_queries(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    value = NumberCompiler(shared_cache=False).xor_real(Fraction(1, 7), 2)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def malformed(*_args: int) -> tuple[()]:
        return ()

    available = SimpleNamespace(xor_rational_query_action=malformed)
    with patch.object(
        kernels, "octal_word_module", side_effect=(None, available, available)
    ):
        assert value.high_support().fractional_msd
        with pytest.raises(ValueError, match="packet"):
            value.high_support()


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
@pytest.mark.parametrize(
    ("multiplier", "error", "checks"),
    ((2, "output mismatch", 2), (3, "issuer charge", 1)),
)
def test_native_rational_query_rejects_forged_high_band(
    multiplier: int,
    error: str,
    checks: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)

    def forged(*args: int) -> object:
        packet = kernel(*args)
        assert type(packet) is tuple
        raw, limit, digits, actions, divmods = cast(tuple[object, ...], packet)
        bands = cast(tuple[tuple[object, ...], ...], raw)
        high = list(bands[1])
        if multiplier == 3:
            work = high[7]
            assert type(work) is int
            high[7] = work + 1
        else:
            high[5] = flipped_first_output(high[5])
        return ((bands[0], tuple(high), bands[2]), limit, digits, actions, divmods)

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
    ) as checked:
        with pytest.raises(ValueError, match=error):
            NumberCompiler(shared_cache=False).xor_real(
                Fraction(1, 7), multiplier
            ).high_support()
    assert checked.call_count == checks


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
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "tests.validation.reversal.installed_xor_rational_query_fixture",
            "--source-child",
        ],
        check=True,
        capture_output=True,
        timeout=30,
    )


@pytest.mark.requires_native
@pytest.mark.parametrize("source", (Fraction(1, 7), Fraction(2, 5), Fraction(4, 7)))
def test_three_rational_query_one_entry_matches_checked_fallback(
    source: Fraction, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = NumberCompiler(shared_cache=False).xor_real(source, 3).high_support()
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)
    calls: list[tuple[int, ...]] = []

    def counted(*args: int) -> object:
        calls.append(args)
        return kernel(*args)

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
    ) as checked:
        actual = NumberCompiler(shared_cache=False).xor_real(source, 3).high_support()
    assert actual == expected and len(calls) == 1 and calls[0][-1] == 3
    assert checked.call_count == 3


def test_three_exceptional_cycle_refuses_before_native_lookup(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", "1")

    def forbidden() -> None:
        raise AssertionError("exceptional source entered native resolution")

    monkeypatch.setattr(kernels, "octal_word_module", forbidden)
    with pytest.raises(ValueError, match="two-sided phase"):
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 3), 3).high_support()


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("source", "multiplier", "expected_divmods"),
    (
        (Fraction(1, 2), 2, 1),
        (Fraction(1, 8), 3, 1),
        (Fraction(9, 8), 2, 1),
        (Fraction(1, 7), 2, None),
    ),
)
def test_rational_native_counts_exact_source_divmods(
    source: Fraction,
    multiplier: int,
    expected_divmods: int | None,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.octal_word_module()
    assert module is not None
    kernel = getattr(module, "xor_rational_query_action", None)
    assert callable(kernel)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY", raising=False)
    expected = (
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()
    )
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
    ) as checks:
        actual = (
            NumberCompiler(shared_cache=False)
            .xor_real(source, multiplier)
            .high_support()
        )
    assert actual == expected and len(packets) == 1 and checks.call_count == 3
    packet = packets[0]
    assert type(packet) is tuple
    fields = cast(tuple[object, ...], packet)
    source_digits, divmods = fields[2], fields[-1]
    assert type(source_digits) is int and type(divmods) is int
    assert divmods == (source_digits if expected_divmods is None else expected_divmods)
    if expected_divmods is not None:
        assert divmods < source_digits

    def forged(*args: int) -> object:
        original: object = kernel(*args)
        assert type(original) is tuple
        values = cast(tuple[object, ...], original)
        count = values[-1]
        assert type(count) is int
        return (*values[:-1], count + 1)

    monkeypatch.setattr(
        kernels,
        "octal_word_module",
        lambda: SimpleNamespace(xor_rational_query_action=forged),
    )
    with pytest.raises(ValueError, match="source division accounting"):
        NumberCompiler(shared_cache=False).xor_real(source, multiplier).high_support()

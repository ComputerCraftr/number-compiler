"""Backward digits remain bound to the reduced source and ordered seams."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.fields.backward_radix import (
    backward_radix_work_bound,
    checked_backward_band,
)
from tests.support.backward_radix import proposal


def test_missing_backend_is_cached_and_failures_are_not(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def missing(name: str) -> None:
        calls.append(1)
        raise ModuleNotFoundError(name=name)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "import_module", missing)
    for _ in range(2):
        assert checked_backward_band(Fraction(1, 7), 10, 0, 2, max_work=1000) is None
    assert len(calls) == 1

    def broken(name: str) -> None:
        calls.append(1)
        raise ModuleNotFoundError("nested native dependency", name="nested_dependency")

    monkeypatch.setattr(kernels, "import_module", broken)
    for _ in range(2):
        with pytest.raises(ModuleNotFoundError, match="nested native dependency"):
            checked_backward_band(Fraction(1, 7), 10, 0, 2, max_work=1000)
    assert len(calls) == 3


@pytest.mark.parametrize("radix", (6, 8, 10, 14))
@pytest.mark.parametrize("start", (0, 1, 31, 2**40 + 17))
def test_checked_backward_band_matches_source(
    radix: int, start: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    source = Fraction(3, 11)
    result = checked_backward_band(source, radix, start, 12, max_work=100_000)
    assert result is not None and result.source == source
    forward = 3 * pow(radix, start, 11) % 11
    assert forward * result.initial_remainder % 11 == 9
    state = result.initial_remainder
    for digit in result.digits:
        prior = state * pow(radix, -1, 11) % 11
        assert radix * prior == state + 11 * digit
        state = prior
    assert result.final_remainder == state and result.digit_steps == 12


def test_backward_declines_before_backend_for_nonperiodic_or_unfunded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        raise AssertionError("declined source reached backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "reverse_quotients_module", forbidden)
    for source, radix, work in (
        (Fraction(1, 6), 10, 100_000),
        (Fraction(2), 10, 100_000),
        (Fraction(3, 11), 10, 1),
        (Fraction(1, 2**31 + 1), 10, 100_000),
    ):
        assert checked_backward_band(source, radix, 0, 8, max_work=work) is None
    assert checked_backward_band(Fraction(3, 11), 10, 0, 4097, max_work=100_000) is None
    assert checked_backward_band(Fraction(3, 11), 37, 0, 8, max_work=100_000) is None


@pytest.mark.parametrize("field", (0, 1, 2, 3, 4, 5, 6))
def test_backward_rejects_forged_packet(
    field: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def altered(*args: int) -> tuple[object, ...]:
        packet = list(proposal(*args))
        if field == 0:
            data = packet[0]
            assert isinstance(data, bytes)
            digits = bytearray(data)
            digits[0] = (digits[0] + 1) % args[2]
            packet[0] = bytes(digits)
        else:
            value = packet[field]
            assert type(value) is int
            packet[field] = value + 1
        return tuple(packet)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=altered),
    )
    with pytest.raises(ValueError, match="backward radix"):
        checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=100_000)


def test_public_work_bound_is_the_native_admission_boundary(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def counted(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(1)
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=counted),
    )
    bound = backward_radix_work_bound(8, 5, 11)
    assert checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=bound - 1) is None
    assert not calls
    assert checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=bound) is not None
    assert calls == [1]

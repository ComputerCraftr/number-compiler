"""Single-digit periodic sources need no chronological period scan."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler import kernels
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.sequences.double_reverse import rational
from number_compiler.sequences.reverse_add.periodic_digit import (
    checked_two_tick_digit_band,
)
from tests.support.backward_radix import proposal


@pytest.mark.parametrize(
    ("source", "radix", "digit"),
    (
        (Fraction(1, 9), 10, 4),
        (Fraction(1, 3), 10, 3),
        (Fraction(4, 9), 10, 7),
        (Fraction(1, 4), 9, 0),
        (Fraction(1, 5), 6, 4),
        (Fraction(1, 7), 8, 4),
        (Fraction(1, 13), 14, 4),
    ),
)
def test_period_one_two_tick_uses_one_checked_entry(
    source: Fraction, radix: int, digit: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls: list[int] = []

    def action(a: int, q: int, base: int, start: int, count: int) -> tuple[object, ...]:
        calls.append(count)
        return proposal(a, q, base, start, count)

    def forbidden(*args: int) -> tuple[int, int]:
        raise AssertionError("period digits were scanned")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    monkeypatch.setattr(rational, "_next", forbidden)
    assert (
        NumberCompiler(shared_cache=False).rational_reverse_band(
            source, 2, 2**40 + 17, 8, FamilyId.REVERSE_ADD, base=radix
        )
        == (digit,) * 8
    )
    assert calls == [1]


def test_period_one_declines_at_width_or_cap_before_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        raise AssertionError("declined source reached backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "reverse_quotients_module", forbidden)
    assert checked_two_tick_digit_band(Fraction(5, 9), 10, 8, 4096) is None
    assert checked_two_tick_digit_band(Fraction(1, 9), 10, 8, 4) is None
    assert checked_two_tick_digit_band(Fraction(1, 7), 10, 8, 4096) is None


def test_period_one_rejects_tampered_source(monkeypatch: pytest.MonkeyPatch) -> None:
    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        fields = list(proposal(a, q, radix, start, count))
        fields[0] = b"\x02"
        return tuple(fields)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    with pytest.raises(ValueError, match="backward radix"):
        checked_two_tick_digit_band(Fraction(1, 9), 10, 8, 4096)

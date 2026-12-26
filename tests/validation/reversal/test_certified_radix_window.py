"""A native finite window cannot issue or change certified source digits."""

import sys
from fractions import Fraction
from types import SimpleNamespace
from unittest.mock import Mock

import pytest

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.fields.certified_pi import PiOffset, pi_scaled_floor
from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    EOffset,
    golden_ratio,
)
from number_compiler.sequences.double_reverse import open_h_pair, radix_window


def install_window_probe(
    monkeypatch: pytest.MonkeyPatch, corruption: str = ""
) -> list[int]:
    calls: list[int] = []

    def action(encoded: int, base: int, factor: int, width: int) -> tuple[object, ...]:
        calls.append(encoded)
        q = encoded
        row = bytearray(width)
        for i in range(width - 1, -1, -1):
            q, row[i] = divmod(q, base)
        result = OrderedRadixResponse(base, factor).open_window(row)
        if corruption == "source":
            row[0] = (row[0] + 1) % base
        elif corruption == "action":
            result[0] = (result[0] + 1) % base
        return (
            bytes(row),
            q,
            bytes(result),
            width + int(corruption == "work"),
            6 * width,
            (width - 1) // 2,
            0 if sys.version_info >= (3, 13) else 2,
        )

    def pi_action(
        offset: int, base: int, exponent: int, factor: int, width: int
    ) -> object:
        charges: list[int] = []
        encoded = pi_scaled_floor(
            PiOffset(offset), exponent, 4096, charges.append, radix=base
        )
        packet = action(encoded, base, factor, width)
        fields = list(packet)
        if sys.version_info < (3, 13):
            fields[6] = 1
        return (
            *fields,
            sum(charges) + int(corruption == "pi_cost"),
            1,
            6 + int(corruption == "pi_stats"),
        )

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=action, pi_radix_window=pi_action),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    return calls


@pytest.mark.parametrize(
    "radix,multiplier", [(10, 2), (10, 5), (6, 2), (6, 3), (14, 2)]
)
@pytest.mark.parametrize(
    "source", [PiOffset(120), EOffset(120), golden_ratio(), Fraction(2)]
)
def test_checked_source_window_matches_existing_route(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    source: CertifiedReal | Fraction,
) -> None:
    kw = dict(
        max_steps=2,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=radix,
        multiplier=multiplier,
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 2, 0, 6, **kw)
    calls = install_window_probe(monkeypatch)
    assert radix_window.root_even_band(source, 2, 0, 6, **kw) == expected
    assert len(calls) == 1


@pytest.mark.parametrize("corruption", ("source", "action", "work"))
def test_checked_window_refuses_corruption_and_unfunded_speculation(
    monkeypatch: pytest.MonkeyPatch,
    corruption: str,
) -> None:
    calls = install_window_probe(monkeypatch, corruption)
    monkeypatch.setattr(radix_window, "certified_scaled_floor", Mock(return_value=150))
    kw = dict(max_steps=2, max_state_bits=256, radix=6, multiplier=2)
    with pytest.raises(ValueError, match="checked radix window"):
        radix_window.root_even_band(EOffset(), 2, 0, 3, max_work=100, **kw)
    calls.clear()
    radix_window.root_even_band(EOffset(), 2, 0, 3, max_work=8, **kw)
    assert not calls


@pytest.mark.parametrize(
    "corruption", ("source", "action", "work", "pi_cost", "pi_stats")
)
def test_native_pi_window_rejects_tampering(
    monkeypatch: pytest.MonkeyPatch, corruption: str
) -> None:
    calls = install_window_probe(monkeypatch, corruption)
    with pytest.raises(ValueError, match="(?:checked radix window|native pi)"):
        radix_window.root_even_band(
            PiOffset(120),
            2,
            0,
            6,
            max_steps=2,
            max_state_bits=4096,
            max_work=1_000_000,
            radix=14,
            multiplier=2,
        )
    assert len(calls) == 1


def test_native_pi_window_negative_exponent_uses_pure_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls = install_window_probe(monkeypatch)
    result = radix_window.root_even_band(
        PiOffset(120),
        2,
        -20,
        5,
        max_steps=2,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=10,
        multiplier=2,
    )
    assert result == (0, 0, 0, 0, 0)
    assert not calls

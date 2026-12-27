"""The certified zero halo short-circuits only after existing admission."""

from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import Literal

import pytest

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    EOffset,
    certified_scaled_floor,
    golden_ratio,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_h_pair, radix_window


@pytest.mark.parametrize(
    "radix,multiplier", ((10, 2), (10, 5), (6, 2), (6, 3), (14, 2))
)
@pytest.mark.parametrize(
    "source", (Fraction(2), PiOffset(120), EOffset(120), golden_ratio())
)
def test_certified_zero_halo_skips_scalar_rows(
    source: Fraction | CertifiedReal,
    radix: int,
    multiplier: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("zero halo replayed the scalar H action")

    monkeypatch.setattr(OrderedRadixResponse, "open_window", forbidden)
    monkeypatch.setattr(radix_window, "relative_cell_with_carry", forbidden)
    assert (
        radix_window.root_even_band(
            source,
            64,
            -150,
            40,
            max_steps=64,
            max_state_bits=4096,
            max_work=1_000_000,
            radix=radix,
            multiplier=multiplier,
        )
        == (0,) * 40
    )


def test_zero_halo_keeps_budget_and_tick_refusal_before_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("unfunded source was acquired")

    monkeypatch.setattr(radix_window, "certified_scaled_floor", forbidden)
    source = EOffset(120)
    common = dict(max_steps=64, max_state_bits=4096, radix=6, multiplier=2)
    with pytest.raises(BudgetExhausted):
        radix_window.root_even_band(source, 64, -150, 40, max_work=2375, **common)
    with pytest.raises(ValueError, match="even"):
        radix_window.root_even_band(source, 63, -150, 40, max_work=1_000_000, **common)
    with pytest.raises(BudgetExhausted):
        radix_window.root_even_band(
            source,
            64,
            -150,
            40,
            max_work=1_000_000,
            max_steps=64,
            max_state_bits=100,
            radix=6,
            multiplier=2,
        )


def test_zero_halo_preserves_explicit_native_proposals(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[str] = []

    def checked(*_args: int) -> None:
        calls.append("checked")
        return None

    def one_pair(*_args: object, **_kwargs: object) -> None:
        calls.append("one_pair")
        return None

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=checked),
    )
    common = dict(
        max_steps=64, max_state_bits=4096, max_work=1_000_000, radix=6, multiplier=2
    )
    assert radix_window.root_even_band(Fraction(2), 64, -150, 40, **common) == (0,) * 40
    assert calls == ["checked"]
    calls.clear()
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW")
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    monkeypatch.setattr(open_h_pair, "try_open_h_pair", one_pair)
    assert radix_window.root_even_band(Fraction(2), 2, -150, 40, **common) == (0,) * 40
    assert calls == ["one_pair"]


def test_nonzero_halo_keeps_ordered_scalar_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    original = OrderedRadixResponse.open_window
    calls: list[int] = []

    def tracked(self: OrderedRadixResponse, digits: bytes | bytearray) -> bytearray:
        calls.append(len(digits))
        return original(self, digits)

    monkeypatch.setattr(OrderedRadixResponse, "open_window", tracked)
    result = radix_window.root_even_band(
        golden_ratio(),
        4,
        0,
        6,
        max_steps=64,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=6,
        multiplier=2,
    )
    assert len(result) == 6 and calls == [10, 8]


def test_zero_halo_uses_one_certified_source_read(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def counted(
        source: CertifiedReal,
        digits: int,
        max_state_bits: int,
        charge: Callable[[int], None],
        *,
        radix: int = 8,
    ) -> int:
        calls.append(1)
        return certified_scaled_floor(
            source, digits, max_state_bits, charge, radix=radix
        )

    monkeypatch.setattr(radix_window, "certified_scaled_floor", counted)
    result = radix_window.root_even_band(
        EOffset(120),
        64,
        -150,
        40,
        max_steps=64,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=6,
        multiplier=2,
    )
    assert result == (0,) * 40 and calls == [1]


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("2rev10", "5rev10", "2rev6", "3rev6", "2rev14"))
def test_installed_real_zero_halo_cli(
    mode: Literal["native", "pure"], family: str, tmp_path: Path
) -> None:
    import json

    from tests.support.installed_wheel_fixture import (
        find_installed_interpreter,
        run_installed_console,
    )

    python = find_installed_interpreter(mode)
    if python is None:
        pytest.fail("installed wheel interpreter is not configured")
    result = run_installed_console(
        python,
        tmp_path,
        family,
        "--seed",
        "120+pi",
        "--nth",
        "64",
        "--max-steps",
        "64",
        "--spatial-band-start",
        "-150",
        "--spatial-band-count",
        "40",
        "--format",
        "json",
    )
    band = json.loads(result.stdout)["info"]["spatial.digit-band"]
    assert band["start"] == -150 and band["digits"] == [0] * 40

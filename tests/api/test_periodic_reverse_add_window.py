"""Selected periodic reverse-add reads preserve the complete endpoint."""

import json
from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler import kernels
from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.rational import rational_window
from number_compiler.sequences.reverse_add.periodic_window import (
    WindowDecline,
    periodic_reverse_add_window,
)
from tests.support.backward_radix import altered_proposal, proposal


@pytest.mark.parametrize("radix", (6, 8, 10, 14))
@pytest.mark.parametrize("source", (Fraction(1, 7), Fraction(1, 11), Fraction(3, 13)))
def test_selected_window_matches_exact_endpoint(
    radix: int, source: Fraction, monkeypatch: pytest.MonkeyPatch
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    expected = compiler.nth_rational_reverse_add(source, 1, radix)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    for start in (1, 2, 9):
        result = periodic_reverse_add_window(source, radix, start, 8, 4096)
        if isinstance(result, tuple):
            assert result == rational_window(expected, radix, start, 8)
        assert compiler.rational_reverse_band(
            source, 1, start, 8, FamilyId.REVERSE_ADD, base=radix
        ) == rational_window(expected, radix, start, 8)


def test_neutral_cycle_and_unresolved_suffix(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    # 0.09 repeating plus 0.90 repeating normalizes to exactly one.
    assert periodic_reverse_add_window(Fraction(1, 11), 10, 1, 10, 4096) == (0,) * 10
    assert (
        periodic_reverse_add_window(Fraction(1, 11), 10, 1, 1, 4096)
        is WindowDecline.UNRESOLVED
    )
    # The funded endpoint bound must hold before entering the source issuer.
    assert periodic_reverse_add_window(Fraction(1, 11), 10, 1, 10, 8) is None


def test_selected_route_and_tampered_source(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    calls: list[int] = []

    def counted(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(count)
        return proposal(a, q, radix, start, count)

    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=counted),
    )
    compiler = NumberCompiler(shared_cache=False)
    expected = rational_window(
        compiler.nth_rational_reverse_add(Fraction(1, 7), 1), 10, 1, 4
    )
    calls.clear()

    def forbidden(*args: object, **kwargs: object) -> Fraction:
        raise AssertionError("complete endpoint was evaluated")

    monkeypatch.setattr(NumberCompiler, "nth_rational_reverse_add", forbidden)
    assert (
        compiler.rational_reverse_band(Fraction(1, 7), 1, 1, 4, FamilyId.REVERSE_ADD)
        == expected
    )
    assert calls == [8]

    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=altered_proposal),
    )
    with pytest.raises(ValueError, match="backward radix"):
        periodic_reverse_add_window(Fraction(1, 7), 10, 1, 4, 4096)


def test_declines_keep_endpoint_and_budget_authority(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    compiler = NumberCompiler(shared_cache=False)
    # A one-column lookahead cannot certify the all-neutral 1/11 orbit.
    assert compiler.rational_reverse_band(
        Fraction(1, 11), 1, 1, 1, FamilyId.REVERSE_ADD
    ) == (0,)
    with pytest.raises(BudgetExhausted, match="radix period"):
        compiler.rational_reverse_band(
            Fraction(1, 11), 1, 1, 1, FamilyId.REVERSE_ADD, max_state_bits=7
        )


def test_missing_native_is_loaded_once_across_selected_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def missing(name: str) -> None:
        calls.append(1)
        raise ModuleNotFoundError(name=name)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "import_module", missing)
    compiler = NumberCompiler(shared_cache=False)
    for _ in range(2):
        assert compiler.rational_reverse_band(
            Fraction(1, 11), 1, 1, 1, FamilyId.REVERSE_ADD
        ) == (0,)
    assert calls == [1]


def test_checked_short_period_funds_a_long_selected_window(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    source = Fraction(1, 11)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", raising=False)
    endpoint = compiler.nth_rational_reverse_add(source, 1, 10)
    expected = rational_window(endpoint, 10, 1, 4094)
    calls: list[tuple[int, int]] = []

    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append((start, count))
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    assert compiler.rational_reverse_band(
        source, 1, 1, 4094, FamilyId.REVERSE_ADD, base=10
    ) == expected
    assert calls == [(0, 4096)]
    calls.clear()
    # A larger selection still exceeds the single authenticated-band cap.
    assert periodic_reverse_add_window(source, 10, 1, 4095, 4096) is None
    assert periodic_reverse_add_window(source, 10, 1, 4094, 13) is None
    assert calls == []
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=altered_proposal),
    )
    with pytest.raises(ValueError, match="backward radix"):
        periodic_reverse_add_window(source, 10, 1, 4094, 4096)


def test_cli_long_periodic_band_matches_exact_endpoint(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    source = Fraction(1, 11)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", raising=False)
    endpoint = NumberCompiler(shared_cache=False).nth_rational_reverse_add(source, 1)
    expected = rational_window(endpoint, 10, 1, 4094)
    calls: list[int] = []

    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(count)
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    assert main(
        [
            "reverse-add",
            "--seed",
            "1/11",
            "--nth",
            "1",
            "--spatial-band-start",
            "1",
            "--spatial-band-count",
            "4094",
            "--format",
            "json",
        ],
        shared_cache=False,
    ) == 0
    band = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    assert band["start"] == 1
    assert band["digits"] == list(expected)
    assert calls == [4096]

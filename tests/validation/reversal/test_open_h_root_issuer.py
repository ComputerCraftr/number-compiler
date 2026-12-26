"""Only one exact open pair is issued after the root source guards."""

from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_h_pair


@pytest.mark.parametrize(
    "family,base,multiplier",
    [
        (FamilyId.DOUBLE_REVERSE, 10, 2),
        (FamilyId.FIVE_REVERSE, 10, 5),
        (FamilyId.TWO_REVERSE_SIX, 6, 2),
        (FamilyId.THREE_REVERSE_SIX, 6, 3),
        (FamilyId.TWO_REVERSE_FOURTEEN, 14, 2),
    ],
)
def test_exact_root_halo_and_multi_pair_fallback(
    monkeypatch: pytest.MonkeyPatch, family: FamilyId, base: int, multiplier: int
) -> None:
    calls: list[bytes] = []

    def pair(row: bytes, radix: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        assert (radix, factor, ports) == (base, multiplier, False)
        calls.append(row)
        digits = bytes(
            (
                factor * ((factor * b) % radix + (factor * a) // radix)
                + factor * ((factor * c) % radix + (factor * b) // radix) // radix
            )
            % radix
            for a, b, c in zip(row, row[1:], row[2:], strict=False)
        )
        return digits, b""

    compiler = NumberCompiler(shared_cache=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    expected = compiler.root_reverse_band(Fraction(2), 2, 2, 8, 11, family)
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=pair),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    assert compiler.root_reverse_band(Fraction(2), 2, 2, 8, 11, family) == expected
    assert len(calls) == 1 and len(calls[0]) == 13
    compiler.root_reverse_band(Fraction(2), 2, 4, 8, 11, family)
    assert len(calls) == 1
    with pytest.raises(BudgetExhausted):
        compiler.root_reverse_band(Fraction(2), 2, 2, 8, 11, family, max_work=1)
    assert len(calls) == 1


def test_open_pair_missing_native_and_invalid_response(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", lambda: None)
    assert open_h_pair.try_open_h_pair(bytearray([1, 2, 3]), 6, 2) is None

    def bad_pair(
        _row: bytes, _radix: int, _factor: int, _ports: bool
    ) -> tuple[bytes, bytes]:
        return bytes([6]), b""

    native = SimpleNamespace(open_even_h_pair=bad_pair)
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", lambda: native)
    with pytest.raises(ValueError, match="invalid open H"):
        open_h_pair.try_open_h_pair(bytearray([1, 2, 3]), 6, 2)


@pytest.mark.parametrize("family", ["2rev10", "5rev10", "2rev6", "3rev6", "2rev14"])
def test_open_pair_is_reached_from_root_cli(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], family: str
) -> None:
    from number_compiler.api.cli import main

    calls: list[bytes] = []

    def pair(row: bytes, radix: int, factor: int, ports: bool) -> tuple[bytes, bytes]:
        assert ports is False
        calls.append(row)
        return bytes(
            (
                factor * ((factor * b) % radix + (factor * a) // radix)
                + factor * ((factor * c) % radix + (factor * b) // radix) // radix
            )
            % radix
            for a, b, c in zip(row, row[1:], row[2:], strict=False)
        ), b""

    band = (
        [
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "8",
            "--spatial-band-count",
            "11",
        ]
        if family == "2rev10"
        else ["--spatial-band-start", "8", "--spatial-band-count", "11"]
    )
    args = [family, "--seed", "sqrt(2)", "--nth", "2", "--format", "json", *band]
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    assert main(args, shared_cache=False) == 0
    baseline = capsys.readouterr().out
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_even_h_pair=pair),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", "1")
    assert main(args, shared_cache=False) == 0
    assert capsys.readouterr().out == baseline
    assert len(calls) == 1 and len(calls[0]) == 13

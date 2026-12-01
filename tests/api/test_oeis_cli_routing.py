"""Coordinate and execution guards for the shared OEIS CLI adapter."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.api.cli_oeis import OEISProjection, OEISRequest
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import MersenneTermQuery, PrimeTermQuery, TermQuery
from tests.support.oeis import oeis_rows


def test_power10_prime_rank_keeps_public_coordinate(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = ["A000040", "--nth-power10", "1", "--format", "json"]
    request = parse_request(args)
    assert isinstance(request, OEISRequest)
    assert request.native is not None and request.native.execution == PrimeTermQuery(9)
    assert main(args, shared_cache=False) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["index"] == {"encoding": "power10", "exponent": 1}
    assert result["family"] == "a000040"
    assert result["index_unit"] == "oeis_index"
    assert result["value"] == "29"


def test_mersenne_zero_is_only_an_oeis_boundary() -> None:
    request = parse_request(["a000225", "--nth", "0"])
    assert isinstance(request, OEISRequest) and request.native is None
    with pytest.raises(ValueError, match="Mersenne exponent/index"):
        MersenneTermQuery(0)


@pytest.mark.parametrize(
    ("identifier", "projection"),
    (
        ("A006577", OEISProjection.COLLATZ_FIRST_ONE),
        ("A000351", OEISProjection.POW5_DIGITS),
    ),
)
def test_direct_oeis_projections_match_the_complete_finite_reference(
    identifier: str,
    projection: OEISProjection,
    capsys: pytest.CaptureFixture[str],
) -> None:
    for index, expected in oeis_rows(identifier):
        args = [identifier, "--nth", str(index), "--format", "json"]
        request = parse_request(args)
        assert isinstance(request, OEISRequest)
        assert request.index == index and request.native is None
        assert request.command.projection is projection
        assert main(args, shared_cache=False) == 0
        packet = json.loads(capsys.readouterr().out)
        assert packet["family"] == identifier.lower()
        assert packet["index_unit"] == "oeis_index" and packet["index"] == index
        assert packet["value"] == str(expected)


def test_shifted_reversal_uses_public_index_and_projected_bit_budget(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = ["a036447", "--nth", "1", "--max-index-bits", "1"]
    request = parse_request(args)
    assert isinstance(request, OEISRequest) and request.index == 1
    assert request.native is not None and request.native.index == 2
    assert main([*args, "--max-output-bits", "2"]) == 0
    assert capsys.readouterr().out == "2\n"
    assert main([*args, "--max-output-bits", "1"]) == 2
    assert capsys.readouterr().out == ""


def test_reversal_projection_never_rounds_an_inconsistent_native_value(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def inconsistent(
        _compiler: NumberCompiler, _query: TermQuery, *, max_bits: int
    ) -> int:
        return 3

    monkeypatch.setattr(NumberCompiler, "nth", inconsistent)
    assert main(["a036447", "--nth", "0"]) == 2
    output = capsys.readouterr()
    assert output.out == ""
    assert "not divisible" in output.err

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


@pytest.mark.parametrize(
    ("identifier", "index", "expected"),
    (
        ("A000040", 1, "2"),
        ("A000215", 0, "3"),
        ("A000225", 0, "0"),
        ("A000351", 3, "125"),
        ("A000720", 20, "8"),
        ("A006577", 27, "111"),
        ("A006960", 0, "196"),
        ("A008884", 0, "27"),
        ("A036447", 0, "1"),
        ("A045539", 0, "1"),
        ("A367620", 1, "20"),
        ("A386792", 0, "8"),
    ),
)
def test_every_oeis_command_accepts_metrics_with_its_public_coordinate(
    identifier: str,
    index: int,
    expected: str,
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [identifier, "--nth", str(index), "--info", "metrics", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] == expected
    metrics = packet["info"]["metrics"]
    assert metrics["schema_version"] == 9
    assert metrics["family"] == identifier.lower()
    assert metrics["index"] == index
    assert metrics["index_unit"] == "oeis_index"


def test_direct_oeis_metrics_count_actual_first_hit_and_row_issuance(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(["A006577", "--nth", "27", "--info", "metrics", "--format", "json"]) == 0
    )
    collatz = json.loads(capsys.readouterr().out)["info"]["metrics"]
    assert collatz["source_work"]["collatz_first_hit_physical_ticks"] == 111
    assert collatz["source_work"]["collatz_first_hit_terminal_actions"] == 1

    assert main(["A000351", "--nth", "3", "--info", "metrics", "--format", "json"]) == 0
    power = json.loads(capsys.readouterr().out)["info"]["metrics"]
    assert power["source_work"]["mahler_cf_direct_row_issuances"] == 1
    assert "mahler_cf_direct_row_tile_hits" not in power["source_work"]


def test_direct_oeis_metrics_text_and_unavailable_boundary(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["A000351", "--nth", "2", "--info", "metrics"]) == 0
    result = capsys.readouterr()
    assert result.out == "25\n"
    assert (
        json.loads(result.err)["metrics"]["source_work"][
            "mahler_cf_direct_row_issuances"
        ]
        == 1
    )

    assert main(["A000225", "--nth", "0", "--info", "metrics", "--format", "json"]) == 0
    metrics = json.loads(capsys.readouterr().out)["info"]["metrics"]
    assert metrics["status"] == "unavailable"
    assert "source_work" not in metrics
    assert metrics["execution_metrics_scope"] == "unavailable_for_this_boundary"

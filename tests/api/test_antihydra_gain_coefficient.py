"""The public gain receiver binds the selected arithmetic coordinate."""

from __future__ import annotations

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import AntihydraTermQuery
from tests.support.gain_reference import gain_reference, literal_gain

_OBSERVATION = "arithmetic.gain-hasse"


@pytest.mark.parametrize("excess", (False, True))
def test_selected_gain_api_matches_literal_and_bounds_the_source(excess: bool) -> None:
    compiler = NumberCompiler(shared_cache=False)
    query = AntihydraTermQuery(257, max_steps=19)
    result = compiler.project_antihydra_gain_coefficient(query, 113, 19, shifted=excess)
    assert result.value == literal_gain(257, 113, 19, excess=excess)
    assert result.prefix_steps == 19 and result.algorithm == "dyadic-block"
    assert 0 < result.coefficient_terms <= 20 and result.block_reads > 0


@pytest.mark.parametrize("excess", (False, True))
def test_astronomical_gain_edges_and_middle_have_independent_controls(
    excess: bool,
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    ticks = 1 << 4096
    query = AntihydraTermQuery(ticks)
    for order in (9, ticks - 9, ticks - 73):
        result = compiler.project_antihydra_gain_coefficient(
            query, order, 96, shifted=excess
        )
        assert result.value == gain_reference(ticks, order, 96, excess=excess)
        assert result.algorithm == "edge"
        assert result.prefix_steps == min(96, ticks - order)
    order = ticks // 2
    result = compiler.project_antihydra_gain_coefficient(
        query, order, 96, shifted=excess
    )
    assert result.algorithm == "dyadic-block" and result.block_reads > 0
    assert result.value % 256 == gain_reference(
        ticks, order, 8, excess=excess, middle=True
    )
    above_degree = compiler.project_antihydra_gain_coefficient(query, ticks + 1, 96)
    assert above_degree.value == above_degree.prefix_steps == 0


def test_cli_gain_demand_does_not_project_the_full_term(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    ticks, order, bits = 1 << 4096, 9, 31
    real_project = NumberCompiler.project
    source_indices: list[int] = []

    def bounded_project(compiler: NumberCompiler, query: AntihydraTermQuery) -> object:
        source_indices.append(query.index)
        return real_project(compiler, query)

    monkeypatch.setattr(NumberCompiler, "project", bounded_project)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                str(ticks),
                "--no-value",
                "--info",
                _OBSERVATION,
                "--arithmetic-gain-order",
                str(order),
                "--arithmetic-gain-bits",
                str(bits),
                "--format",
                "json",
            ],
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    result = packet["info"][_OBSERVATION]
    assert packet["value"] is None and source_indices == [bits]
    assert result["value"] == gain_reference(ticks, order, bits)
    assert (result["scale"], result["coordinate"], result["gain_point"]) == (
        "dyadic-numerator",
        "total",
        3,
    )


@pytest.mark.parametrize(
    "options",
    (
        ("--arithmetic-gain-bits", "129"),
        ("--arithmetic-gain-order", "-1"),
        ("--arithmetic-gain-max-work", "0"),
        ("--max-steps", "2"),
        ("--max-state-bits", "4"),
    ),
)
def test_cli_gain_declined_inputs(options: tuple[str, str]) -> None:
    assert (
        main(
            ["antihydra", "--nth", "31", "--no-value", "--info", _OBSERVATION, *options]
        )
        == 2
    )


def test_cli_gain_rejects_a_physical_coordinate() -> None:
    with pytest.raises(SystemExit) as error:
        main(
            [
                "antihydra",
                "--nth",
                "31",
                "--no-value",
                "--info",
                _OBSERVATION,
                "--arithmetic-gain-coordinate",
                "physical",
            ]
        )
    assert error.value.code == 2

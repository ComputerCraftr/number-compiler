"""Reverse/add fused parents avoid retired provider and point evaluators."""

from typing import Never

import pytest

from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm
from tests.sequences.reverse_add.support.reverse_cutover import (
    assert_q19_output_authority,
)


@pytest.mark.validation  # N=64 end-to-end reverse point, width and route poisons.
def test_reverse_fused_parent_bypasses_retired_provider_and_higher_point_routes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("reverse fused parent entered a retired point route")

    monkeypatch.setattr(
        "number_compiler.hashlife.execution.continuations.provider_absorption.ProviderAbsorptionArena.point",
        forbidden,
    )
    monkeypatch.setattr(
        "number_compiler.hashlife.execution.continuations.higher_bimachine.HigherBimachineRuntime.point",
        forbidden,
    )
    monkeypatch.setattr(
        "number_compiler.hashlife.execution.continuations.higher_bimachine.HigherBimachineRuntime.point_structural",
        forbidden,
    )
    term = ReverseAddPoweredTerm(196, 64)
    assert term.digit(0) == 8
    assert term.width() == 31
    workspace, occurrence = assert_q19_output_authority(term)
    assert occurrence.temporal_steps == 64
    assert occurrence.output_width == 31
    counters = term.resource_ledger.counters
    assert counters.get("reverse_q19_broadword_semantic_steps", 0) > 0
    assert counters.get("reverse_q19_broadword_endpoint_publications", 0) > 0
    assert counters.get("source_image_primitive_applications", 0) == 0
    assert counters.get("provider_fused_point_evaluations", 0) == 0
    assert workspace is term.published_workspace

"""Reverse/add primitive work remains bounded beneath temporal diamonds."""

import pytest

from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


@pytest.mark.validation  # Independent literal endpoints and real Q19 work.
def test_reverse_source_work_is_recorded_for_independent_endpoints() -> None:
    for steps in (32, 64):
        term = ReverseAddPoweredTerm(196, steps)
        literal = 196
        for _ in range(steps):
            literal += int(str(literal)[::-1])
        assert term.digit(0) == literal % 10
        counters = term.metrics().resource_work_counters
        assert counters.get("source_image_publications", 0) > 0
        assert (
            counters.get("reverse_q19_punctured_input_grammar_nodes_visited", 0) > 0
            or counters.get("reverse_q19_broadword_endpoint_publications", 0) > 0
        )


@pytest.mark.validation  # N=64 production temporal-prefix poison/counter gate.
def test_reverse_parent_observation_does_not_replay_temporal_prefixes() -> None:
    """A published temporal parent is consumed as one composed action.

    This counter used to equal ``steps - 1`` because the coordinate observer
    expanded both temporal children after the recursive image executor had
    already published the parent diamond.
    """
    term = ReverseAddPoweredTerm(196, 64)
    assert term.digit(0) == 8
    counters = term.metrics().resource_work_counters
    assert counters.get("reverse_temporal_prefix_image_observations", 0) == 0
    assert counters.get("reverse_temporal_published_prefix_uses", 0) == 0

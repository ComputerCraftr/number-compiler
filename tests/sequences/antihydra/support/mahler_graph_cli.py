"""The shared wide-graph request and source refusal assertion."""

import json

from tests.sequences.antihydra.support.mahler_harmonic_reference import mapping

_WIDE_COPIES = 2049
WIDE_GRAPH_ARGS = (
    "antihydra",
    "--nth",
    "0",
    "--no-value",
    "--format",
    "json",
    "--info",
    "temporal.macro",
    "--temporal-macro-kind",
    "graph-action",
    "--fractional-tail",
    f"1/{1 << 4103}",
    "--temporal-macro-copies",
    str(_WIDE_COPIES),
)


def assert_wide_graph_source_refusal(stdout: str) -> None:
    info = mapping(mapping(json.loads(stdout))["info"])
    views = mapping(mapping(info["temporal.macro"])["views"])
    action = mapping(views["graph-action"])
    assert action["status"] == "unavailable"
    assert mapping(action["value"])["requested_copies"] == _WIDE_COPIES

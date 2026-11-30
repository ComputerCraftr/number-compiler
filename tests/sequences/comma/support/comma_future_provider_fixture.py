"""Untrusted source MDD fixtures for rank-free graph diagnostics."""

from collections.abc import Callable

from devtools.experiments.comma import (
    comma_future_candidate_codec as future_provider_codec,
)
from devtools.experiments.comma.comma_semantic_future_artifact import (
    runtime_candidate_record_from_m204_data,
    source_mdd_fields,
)
from devtools.paths import isabelle_root


def candidate_record() -> dict[str, object]:
    class_ids = bytearray([2]) * future_provider_codec.SOURCE_COUNT
    class_ids[0] = 0
    class_ids[1] = 1
    return {
        "format": future_provider_codec.FUTURE_CANDIDATE_FORMAT,
        "authority": "untrusted-source-derived-candidate",
        "state_universe": future_provider_codec.FUTURE_SOURCE_UNIVERSE,
        **source_mdd_fields(class_ids),
        "controls": [["landmine", None], ["fork", 2], ["fork", 2]],
        "ordered_children": [[None, None], [0, 0], [1, 2]],
        "class_rank_candidate": [0, 1, None],
    }


def work_log() -> tuple[list[int], Callable[[int], None]]:
    charges: list[int] = []

    def charge(amount: int) -> None:
        if type(amount) is not int or amount <= 0:
            raise ValueError("test charger received an invalid amount")
        charges.append(amount)

    return charges, charge


def authored_candidate_record() -> dict[str, object]:
    directory = isabelle_root() / "families/comma/audit/comma_semantic_future_instance"
    source = directory.parent / "comma_symbolic_future_class/m204_candidate_data.ML"
    graph = directory / "semantic_future_m204_graph_data.ML"
    return runtime_candidate_record_from_m204_data(
        source.read_text(encoding="utf-8"), graph.read_text(encoding="utf-8")
    )

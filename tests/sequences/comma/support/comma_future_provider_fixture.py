"""Untrusted source MDD fixtures for rank-free graph diagnostics."""

from collections.abc import Callable

from devtools.experiments.comma.comma_semantic_future_artifact import source_mdd_fields
from number_compiler.sequences.comma.future_codec_common import (
    FUTURE_SOURCE_UNIVERSE,
    SOURCE_COUNT,
)
from number_compiler.sequences.comma.future_live_graph import (
    LIVE_GRAPH_AUTHORITY,
    LIVE_GRAPH_FORMAT,
)


def candidate_record() -> dict[str, object]:
    class_ids = bytearray([2]) * SOURCE_COUNT
    class_ids[0] = 0
    class_ids[1] = 1
    return {
        "format": LIVE_GRAPH_FORMAT,
        "authority": LIVE_GRAPH_AUTHORITY,
        "state_universe": FUTURE_SOURCE_UNIVERSE,
        **source_mdd_fields(class_ids),
        "controls": [["landmine", None], ["fork", 2], ["fork", 2]],
        "ordered_children": [[None, None], [0, 0], [1, 2]],
        "live_classes": [False, False, True],
    }


def work_log() -> tuple[list[int], Callable[[int], None]]:
    charges: list[int] = []

    def charge(amount: int) -> None:
        if type(amount) is not int or amount <= 0:
            raise ValueError("test charger received an invalid amount")
        charges.append(amount)

    return charges, charge

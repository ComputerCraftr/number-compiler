"""Untrusted source MDD fixtures for rank-free graph diagnostics."""

from collections.abc import Callable

from devtools.experiments.comma import (
    comma_future_candidate_codec as future_provider_codec,
)
from devtools.experiments.comma.comma_semantic_future_artifact import (
    source_mdd_fields,
)


def candidate_record(*, ranked: bool = True) -> dict[str, object]:
    class_ids = bytearray([2]) * future_provider_codec.SOURCE_COUNT
    class_ids[0] = 0
    class_ids[1] = 1
    record: dict[str, object] = {
        "format": future_provider_codec.FUTURE_CANDIDATE_FORMAT,
        "authority": "untrusted-source-derived-candidate",
        "state_universe": future_provider_codec.FUTURE_SOURCE_UNIVERSE,
        **source_mdd_fields(class_ids),
        "controls": [["landmine", None], ["fork", 2], ["fork", 2]],
        "ordered_children": [[None, None], [0, 0], [1, 2]],
    }
    if ranked:
        record["class_rank_candidate"] = [0, 1, None]
    return record


def work_log() -> tuple[list[int], Callable[[int], None]]:
    charges: list[int] = []

    def charge(amount: int) -> None:
        if type(amount) is not int or amount <= 0:
            raise ValueError("test charger received an invalid amount")
        charges.append(amount)

    return charges, charge

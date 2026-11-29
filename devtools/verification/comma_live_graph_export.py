"""Stage canonical, untrusted rank-free Future graph proposals.

This development codec does not publish an artifact or confer authority. A
production export still requires checked source, graph, and writer theorems.
"""

from __future__ import annotations

import json
from collections.abc import Mapping
from typing import cast

from number_compiler.sequences.comma.future_codec_common import (
    MAX_CANDIDATE_BYTES,
    WorkCharger,
    canonical_json_bytes,
    charge_work_amount,
    preflight_future_candidate,
    reject_duplicate_keys,
)
from number_compiler.sequences.comma.future_live_graph import (
    ParsedLiveGraph,
    parse_live_graph_candidate,
)


def stage_live_graph_bytes(
    record: Mapping[str, object], *, charge_work: WorkCharger
) -> bytes:
    """Validate one bounded proposal and encode its immutable JSON snapshot."""
    snapshot = preflight_future_candidate(record, charge_work=charge_work)
    parse_live_graph_candidate(snapshot, charge_work=charge_work)
    return canonical_json_bytes(snapshot)


def read_staged_live_graph(
    payload: bytes, *, charge_work: WorkCharger
) -> ParsedLiveGraph:
    """Decode canonical proposal bytes without granting production authority."""
    if type(payload) is not bytes:
        raise TypeError("staged future graph payload must be bytes")
    if len(payload) > MAX_CANDIDATE_BYTES:
        raise ValueError("staged future graph exceeds the bounded input size")
    charge_work_amount(charge_work, max(1, (len(payload) + 65_535) // 65_536))
    try:
        raw: object = json.loads(
            payload.decode("utf-8"), object_pairs_hook=reject_duplicate_keys
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("staged future graph is not valid UTF-8 JSON") from exc
    except RecursionError as exc:
        raise ValueError(
            "staged future graph exceeds the parser nesting bound"
        ) from exc
    if type(raw) is not dict:
        raise ValueError("staged future graph JSON root must be an object")
    snapshot = preflight_future_candidate(
        cast(dict[str, object], raw), charge_work=charge_work
    )
    if canonical_json_bytes(snapshot) != payload:
        raise ValueError("staged future graph is not canonical JSON")
    return parse_live_graph_candidate(snapshot, charge_work=charge_work)

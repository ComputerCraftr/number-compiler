"""Bounded immutable artifact JSON for Comma release formats."""

from __future__ import annotations

import json
from collections.abc import Mapping
from typing import Final, cast

from number_compiler.resources.bounded_json import (
    NodeReserver,
    WorkCharger,
    snapshot_canonical_json,
)

MAX_CANDIDATE_BYTES: Final[int] = 2 * 1024 * 1024
MAX_CANDIDATE_JSON_DEPTH: Final[int] = 16
MAX_CANDIDATE_JSON_NODES: Final[int] = 1_048_576


def canonical_json_bytes(
    record: Mapping[str, object], *, sort_keys: bool = True
) -> bytes:
    """Encode an artifact deterministically while rejecting non-JSON values."""
    try:
        text = json.dumps(
            record,
            sort_keys=sort_keys,
            separators=(",", ":"),
            ensure_ascii=True,
            allow_nan=False,
        )
    except (TypeError, ValueError) as exc:
        raise ValueError("future candidate contains non-JSON data") from exc
    return (text + "\n").encode("ascii")


def reject_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    """Reject ambiguous JSON objects before artifact admission."""
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate future candidate JSON key")
        result[key] = value
    return result


def decode_future_candidate_json(payload: bytes) -> dict[str, object]:
    """Read a bounded JSON object while rejecting ambiguous input."""
    if type(payload) is not bytes:
        raise TypeError("future candidate must use immutable bytes")
    if len(payload) > MAX_CANDIDATE_BYTES:
        raise ValueError("future candidate exceeds the bounded input size")
    try:
        raw: object = json.loads(
            payload.decode("utf-8"), object_pairs_hook=reject_duplicate_keys
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("future candidate is not valid UTF-8 JSON") from exc
    except RecursionError as exc:
        raise ValueError(
            "future candidate JSON exceeds the parser nesting bound"
        ) from exc
    if type(raw) is not dict:
        raise ValueError("future candidate JSON root must be an object")
    return cast(dict[str, object], raw)


def preflight_future_candidate(
    record: Mapping[str, object],
    *,
    charge_work: WorkCharger,
    reserve_nodes: NodeReserver | None = None,
) -> dict[str, object]:
    """Snapshot input under the FutureCID JSON and resource limits."""
    return snapshot_canonical_json(
        record,
        max_bytes=MAX_CANDIDATE_BYTES,
        max_depth=MAX_CANDIDATE_JSON_DEPTH,
        max_nodes=MAX_CANDIDATE_JSON_NODES,
        charge_work=charge_work,
        reserve_nodes=reserve_nodes,
    )

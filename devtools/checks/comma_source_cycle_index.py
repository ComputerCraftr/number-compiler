"""Derive the byte-range index from the exact canonical Isabelle export."""

from __future__ import annotations

import argparse
import json
from hashlib import sha256
from pathlib import Path
from typing import cast

from devtools.runs import run_reported
from number_compiler.arithmetic.contracts.input_validation import is_object_list
from number_compiler.sequences.comma.artifact_json import (
    canonical_json_bytes,
    decode_future_candidate_json,
)
from number_compiler.sequences.comma.source_cycle_index import (
    BLOCK_LIMIT_BYTES,
    INDEX_ASSET,
    INDEX_HEADER,
    INDEX_MAGIC,
    INDEX_ROUND,
    INDEX_SECTION,
    MAX_ROUNDS,
    RoundAddress,
    round_address,
)
from number_compiler.sequences.comma.source_cycle_store import (
    SOURCE_CYCLE_ASSET,
    SOURCE_CYCLE_CONTRACT,
    decode_source_cycle_release,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    COMPACT_RECIPE_SCHEMA,
    parse_compact_round,
)


def _record_bytes(value: object) -> bytes:
    if type(value) is not dict:
        raise ValueError("source-cycle index expects a canonical object")
    return canonical_json_bytes(cast(dict[str, object], value), sort_keys=False)[:-1]


def _block(position: int, data: bytes, value: object) -> tuple[int, int, int, bytes]:
    if not 1 <= len(data) <= BLOCK_LIMIT_BYTES:
        raise ValueError("indexed source-cycle block exceeds its size bound")
    pending = [value]
    nodes = 0
    while pending:
        item = pending.pop()
        nodes += 1
        if type(item) is list:
            pending.extend(cast(list[object], item))
        elif type(item) is dict:
            record = cast(dict[str, object], item)
            nodes += len(record)
            pending.extend(record.values())
    return position, len(data), nodes, sha256(data).digest()


def derive_source_cycle_index(native: bytes) -> bytes:
    """Index the old format without altering any checked byte or action."""
    envelope = decode_future_candidate_json(native)
    recipes = cast(dict[str, object], envelope["recipes"])
    rounds = recipes["rounds"]
    if (
        envelope["schema"] != SOURCE_CYCLE_CONTRACT
        or recipes["schema"] != COMPACT_RECIPE_SCHEMA
        or not is_object_list(rounds)
        or not 1 <= len(rounds) <= MAX_ROUNDS
    ):
        raise ValueError("cannot index a foreign source-cycle format")
    cycle = _record_bytes(envelope["cycle"])
    prefix = _record_bytes(envelope["prefix"])
    before_cycle = f'{{"schema":"{SOURCE_CYCLE_CONTRACT}","cycle":'.encode("ascii")
    before_rounds = (
        f',"recipes":{{"schema":"{COMPACT_RECIPE_SCHEMA}","rounds":['.encode("ascii")
    )
    before_prefix = b']},"prefix":'
    payload = bytearray(before_cycle)
    cycle_slice = _block(len(payload), cycle, envelope["cycle"])
    payload.extend(cycle)
    payload.extend(before_rounds)
    entries: list[tuple[RoundAddress, bytes]] = []
    for raw in rounds:
        key, _ = parse_compact_round(raw)
        address = round_address(key)
        encoded = json.dumps(
            raw, ensure_ascii=True, separators=(",", ":"), allow_nan=False
        ).encode("ascii")
        if entries:
            payload.extend(b",")
        entries.append(
            (address, INDEX_ROUND.pack(*address, *_block(len(payload), encoded, raw)))
        )
        payload.extend(encoded)
    payload.extend(before_prefix)
    prefix_slice = _block(len(payload), prefix, envelope["prefix"])
    payload.extend(prefix)
    payload.extend(b"}\n")
    if bytes(payload) != native or len({key for key, _ in entries}) != len(entries):
        raise ValueError("indexed blocks do not reconstruct the native export")
    return b"".join(
        (
            INDEX_HEADER.pack(
                INDEX_MAGIC, sha256(native).digest(), len(native), len(entries)
            ),
            INDEX_SECTION.pack(*prefix_slice),
            INDEX_SECTION.pack(*cycle_slice),
            *(row for _, row in sorted(entries)),
        )
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    package = Path("src/number_compiler")
    parser.add_argument("--export", type=Path, default=package / SOURCE_CYCLE_ASSET)
    parser.add_argument("--output", type=Path, default=package / INDEX_ASSET)
    args = parser.parse_args()
    payload = args.export.read_bytes()
    decode_source_cycle_release(
        payload, sha256(payload).hexdigest(), charge_work=lambda _: None
    )
    data = derive_source_cycle_index(payload)
    args.output.write_bytes(data)
    print(sha256(data).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

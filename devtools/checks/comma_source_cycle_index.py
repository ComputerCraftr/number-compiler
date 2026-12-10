"""Derive the byte-range index from the exact canonical Isabelle export."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import cast
from zlib import compress

from devtools.checks.native_proof_exports import exact_native_payload
from devtools.runs import run_reported
from number_compiler.arithmetic.contracts.input_validation import is_object_list
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.comma.artifact_json import (
    canonical_json_bytes,
    decode_future_candidate_json,
)
from number_compiler.sequences.comma.crt_guard_arena import CRTClockScratch
from number_compiler.sequences.comma.crt_origin_group import group_source_prefix
from number_compiler.sequences.comma.crt_prepared_index import (
    PREPARED_ASSET,
    encode_prepared,
    prepared_payload,
)
from number_compiler.sequences.comma.crt_weighted_clock import (
    CRTContraction,
    clock_parameters,
    phase_arcs,
    solve_guarded_cycle,
)
from number_compiler.sequences.comma.source_cycle_index import (
    BLOCK_LIMIT_BYTES,
    INDEX_ASSET,
    INDEX_HEADER,
    INDEX_MAGIC,
    INDEX_ROUND,
    INDEX_SECTION,
    MAX_ROUNDS,
    RELATIVE_LIMIT_BYTES,
    RoundAddress,
    decode_source_cycle_index,
    round_address,
)
from number_compiler.sequences.comma.source_cycle_store import (
    SOURCE_CYCLE_ASSET,
    SOURCE_CYCLE_CONTRACT,
    decode_source_cycle_release,
    registered_source_cycle_release,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    COMPACT_RECIPE_SCHEMA,
    parse_compact_round,
)
from number_compiler.sequences.comma.weighted_index_locator import PERIOD

SOURCE_CYCLE_NATIVE_EXPORT = "comma/source-cycle-v4.json"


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


def _ignore(_amount: int) -> None:
    pass


def _prepared_source_payload(native: bytes) -> tuple[bytes, bytes]:
    """Derive the same canonical arithmetic closure without a runtime owner."""
    digest = sha256(native).hexdigest()
    release = decode_source_cycle_release(native, digest, charge_work=_ignore)
    ledger = ResourceLedger()
    handle = ledger.register("prepare-comma-crt-index", "observer-scratch")
    with LedgerReservation(ledger, handle) as reservation:
        data = solve_guarded_cycle(
            release.cycle,
            _ignore,
            CRTClockScratch(reservation),
            ledger.bump,
            _ignore,
        )
    prefix_handle = ledger.register("prepare-comma-crt-prefix", "observer-scratch")
    prefix = group_source_prefix(
        release.prefix, LedgerReservation(ledger, prefix_handle), _ignore, _ignore
    )
    contraction = CRTContraction(data, _ignore, _ignore)
    scale, constant, grouping = contraction.grouped_prefix(PERIOD + 1)
    phase = 919
    entry_scale, entry_constant = contraction.prefix(phase)
    for arc in phase_arcs(data, phase, _ignore):
        if arc.chart == ("Entry", 1, 3):
            break
        entry_scale += arc.scale * contraction.power(phase)
        entry_constant += arc.constant
    else:
        raise PermissionError("checked CRT Entry is absent from its phase guard")

    def rational(value: Fraction) -> tuple[int, int]:
        return value.numerator, value.denominator

    relative = json.dumps(
        [
            rational(entry_scale),
            rational(entry_constant),
            rational(scale),
            rational(constant),
            arc.scale_parts,
            arc.constant_parts,
        ],
        separators=(",", ":"),
    ).encode("ascii")
    return relative, encode_prepared(
        digest, data, clock_parameters(data, scale, constant, grouping, prefix)
    )


def derive_source_cycle_index(
    native: bytes, prepared: bytes | None = None, relative: bytes | None = None
) -> bytes:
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
    if relative is None:
        relative, raw = _prepared_source_payload(native)
        if prepared is None:
            prepared = compress(raw, level=9)
    if prepared is None:
        raise ValueError("a supplied Entry projection requires its prepared payload")
    if not 1 <= len(relative) <= RELATIVE_LIMIT_BYTES:
        raise PermissionError("checked CRT Entry projection has a foreign size")
    return b"".join(
        (
            INDEX_HEADER.pack(
                INDEX_MAGIC,
                sha256(native).digest(),
                len(native),
                len(entries),
                len(relative),
            ),
            INDEX_SECTION.pack(*prefix_slice),
            INDEX_SECTION.pack(*cycle_slice),
            *(row for _, row in sorted(entries)),
            relative,
            sha256(prepared).digest(),
        )
    )


def verify_source_cycle_native_export(export_root: Path, packaged_asset: Path) -> str:
    """Bind the packaged navigation index and artifact to the exact native export."""
    native, native_digest = exact_native_payload(
        export_root, packaged_asset, SOURCE_CYCLE_NATIVE_EXPORT, "comma artifact"
    )
    admission = registered_source_cycle_release()
    if admission is None or admission.artifact_sha256 != native_digest:
        raise PermissionError(
            "source-cycle native export lacks its exact registered approval"
        )
    try:
        decoded = decode_source_cycle_release(
            native, native_digest, charge_work=lambda _amount: None
        )
    except (TypeError, ValueError) as error:
        raise ValueError(
            f"native source-cycle export violates its schema: {error}"
        ) from error
    if decoded.artifact_sha256 != native_digest:
        raise PermissionError("source-cycle decoded artifact identity changed")
    index = packaged_asset.with_name(Path(INDEX_ASSET).name).read_bytes()
    decode_source_cycle_index(index, native_digest)
    prepared = packaged_asset.with_name(Path(PREPARED_ASSET).name).read_bytes()
    relative, expected = _prepared_source_payload(native)
    if prepared_payload(prepared) != expected:
        raise PermissionError("prepared CRT index differs from the checked source")
    if index != derive_source_cycle_index(native, prepared, relative):
        raise PermissionError(
            "packaged source-cycle index differs from the native export"
        )
    if registered_source_cycle_release() != admission:
        raise PermissionError(
            "source-cycle approval changed during export verification"
        )
    return native_digest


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
    relative, expected = _prepared_source_payload(payload)
    prepared = compress(expected, level=9)
    data = derive_source_cycle_index(payload, prepared, relative)
    args.output.write_bytes(data)
    args.output.with_name(Path(PREPARED_ASSET).name).write_bytes(prepared)
    print(sha256(data).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

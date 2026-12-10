"""Fixed-width index over exact byte ranges in the checked Comma v4 export."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from struct import Struct
from typing import Final

from number_compiler.sequences.comma.artifact_json import MAX_CANDIDATE_BYTES
from number_compiler.sequences.comma.source_descriptor_candidate import SectorKey

INDEX_ASSET: Final = "kernels/comma_source_cycle_v4.idx"
# This digest is independently checked against the indexed native export by
# the release gate. The header also binds the original theorem's v4 digest.
INDEX_SHA256: Final = "cf2a31c2134c89470954bc78ee2cc611a255518063d39965040ea807d0e6587e"
INDEX_MAGIC: Final = b"NCCIDX03"
RELATIVE_LIMIT_BYTES: Final = 8192
PREPARED_DIGEST_SIZE: Final = 32
INDEX_HEADER: Final = Struct(">8s32sIII")
INDEX_SECTION: Final = Struct(">III32s")
INDEX_ROUND: Final = Struct(">HBBBHIII32s")
MAX_ROUNDS: Final = 4096
BLOCK_LIMIT_BYTES: Final = 32_768
INDEX_DIRECTORY_OFFSET: Final = INDEX_HEADER.size + 2 * INDEX_SECTION.size
MAX_INDEX_BYTES: Final = (
    INDEX_DIRECTORY_OFFSET
    + MAX_ROUNDS * INDEX_ROUND.size
    + PREPARED_DIGEST_SIZE
    + RELATIVE_LIMIT_BYTES
)

RoundAddress = tuple[int, int, int, int, int]


@dataclass(frozen=True, slots=True)
class BlockSlice:
    offset: int
    size: int
    json_nodes: int
    digest: bytes

    def check(self, export_size: int) -> BlockSlice:
        if (
            self.offset < 1
            or not 1 <= self.size <= BLOCK_LIMIT_BYTES
            or not 1 <= self.json_nodes <= self.size
            or self.offset + self.size > export_size
        ):
            raise ValueError("source-cycle index block lies outside its export")
        return self


def round_address(key: SectorKey) -> RoundAddress:
    phase, (kind, leading, delta, coordinate) = key
    return phase, 0 if kind == "Entry" else 1, leading, delta, coordinate


@dataclass(frozen=True, slots=True)
class SourceCycleIndex:
    """Read authenticated fixed records without allocating a mutable directory."""

    data: bytes
    export_size: int
    rounds: int
    prefix: BlockSlice
    cycle: BlockSlice
    prepared_digest: bytes
    relative: bytes

    def locate_round(self, key: SectorKey) -> BlockSlice:
        address = round_address(key)
        lo, hi = 0, self.rounds
        while lo < hi:
            mid = (lo + hi) // 2
            phase, kind, leading, delta, coord, offset, size, json_nodes, digest = (
                INDEX_ROUND.unpack_from(
                    self.data, INDEX_DIRECTORY_OFFSET + mid * INDEX_ROUND.size
                )
            )
            found = (phase, kind, leading, delta, coord)
            if found == address:
                return BlockSlice(offset, size, json_nodes, digest).check(
                    self.export_size
                )
            if found < address:
                lo = mid + 1
            else:
                hi = mid
        raise PermissionError("source-cycle index is missing a demanded action block")


def decode_source_cycle_index(payload: bytes, export_digest: str) -> SourceCycleIndex:
    """Authenticate before admitting navigation or block-digest authority."""
    if (
        type(payload) is not bytes
        or not INDEX_DIRECTORY_OFFSET <= len(payload) <= MAX_INDEX_BYTES
    ):
        raise ValueError("invalid source-cycle index size")
    if sha256(payload).hexdigest() != INDEX_SHA256:
        raise PermissionError("source-cycle index digest differs from native approval")
    magic, source, size, rounds, relative_size = INDEX_HEADER.unpack_from(payload)
    if (
        magic != INDEX_MAGIC
        or source.hex() != export_digest
        or not 1 <= size <= MAX_CANDIDATE_BYTES
        or not 1 <= rounds <= MAX_ROUNDS
        or not 1 <= relative_size <= RELATIVE_LIMIT_BYTES
        or len(payload)
        != INDEX_DIRECTORY_OFFSET
        + rounds * INDEX_ROUND.size
        + PREPARED_DIGEST_SIZE
        + relative_size
    ):
        raise PermissionError("source-cycle index has a different native binding")
    prefix = BlockSlice(*INDEX_SECTION.unpack_from(payload, INDEX_HEADER.size))
    cycle = BlockSlice(
        *INDEX_SECTION.unpack_from(payload, INDEX_HEADER.size + INDEX_SECTION.size)
    )
    return SourceCycleIndex(
        payload,
        size,
        rounds,
        prefix.check(size),
        cycle.check(size),
        payload[-PREPARED_DIGEST_SIZE:],
        payload[-(relative_size + PREPARED_DIGEST_SIZE) : -PREPARED_DIGEST_SIZE],
    )

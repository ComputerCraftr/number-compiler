"""Admit the two reviewed seed-1 2rev10 cut-415 collar audit records."""

from __future__ import annotations

import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from typing import TypedDict, cast

from number_compiler.arithmetic.automata.word_period import primitive_period
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    edge_phase,
)

_LOWER_WIDTH = 414
_COLLAR_WIDTH = 20
_LOWER_BLOCKS = 216
_RETURN_BLOCKS = 2 * _LOWER_BLOCKS
_RECORD_LIMIT = 8192
_REVIEWED = {
    16_384: "5c2fdcd92da98767006b76675e789c2235f26954df2121b57d581645e163260f",
    24_576: "31fdf24dcc62e5d74ef017d1034e3cd7bcf17c4f4857d9b5fc8d460c742ee9ba",
}


class DivisorWitness(TypedDict):
    lag: int
    offset: int
    supports: list[list[str]]
    readouts: list[list[int]]


class CollarRecord(TypedDict):
    schema: str
    seed: int
    anchor: int
    width: int
    phase: int
    source_sha256: str
    upper_edge: str
    aperture_lsd: str
    lower_lanes_lsd: list[str]
    entry_blocks: int
    lower_blocks: int
    return_blocks: int
    entry_support: list[list[str]]
    one_return_support: list[list[str]]
    two_return_image: list[list[str]]
    divisor_witnesses: list[DivisorWitness]


@dataclass(frozen=True, slots=True)
class AdmittedCollar:
    record: CollarRecord
    digest: str


def _digits(word: str, length: int) -> bool:
    return len(word) == length and word.isascii() and word.isdecimal()


def _check_guard(rows: list[list[str]]) -> None:
    if len(rows) != _COLLAR_WIDTH:
        raise ValueError("collar has the wrong width")
    reachable = {""}
    for slot, words in enumerate(rows):
        size = min(3, _COLLAR_WIDTH - slot)
        if not words or any(not _digits(word, size) for word in words):
            raise ValueError("empty or malformed collar support")
        reachable = {word[1:] for word in words if slot == 0 or word[:2] in reachable}
        if not reachable:
            raise ValueError("collar overlap has no admitted word")


def _read(lanes: list[str], offset: int, word: str, first_birth: bool) -> list[int]:
    """Replay the first digit and both half-step carry ports at one cut."""
    digits = tuple(int(lane[offset % _LOWER_BLOCKS]) for lane in lanes) + tuple(
        map(int, word)
    )
    cut = len(lanes)
    middle = cut - int(first_birth)
    later = cut - int(not first_birth)

    def half(position: int) -> int:
        center = position - int(first_birth)
        return stencil_cell(digits[center + 1], digits[center], digits[center - 1])

    def ports(left: int, center: int, right: int) -> tuple[int, int]:
        return right // 5, (2 * (left % 5) + center // 5) // 5

    return [
        digits[cut],
        half(cut),
        *ports(*digits[middle - 1 : middle + 2]),
        *ports(half(later - 1), half(later), half(later + 1)),
    ]


def _check_readouts(record: CollarRecord) -> None:
    witnesses = record["divisor_witnesses"]
    if [case["lag"] for case in witnesses] != [
        _RETURN_BLOCKS // 3,
        _RETURN_BLOCKS // 2,
    ]:
        raise ValueError("missing a maximal proper-divisor witness")
    lanes = record["lower_lanes_lsd"]
    for case in witnesses:
        offset = case["offset"]
        first, second = case["readouts"]
        if not 0 <= offset < _RETURN_BLOCKS or first == second:
            raise ValueError("invalid proper-divisor readout distinction")
        for phase, support, expected in zip(
            (offset, (offset + case["lag"]) % _RETURN_BLOCKS),
            case["supports"],
            (first, second),
            strict=True,
        ):
            if not support or any(
                not _digits(word, 3)
                or _read(lanes, phase, word, record["phase"] in (0, 3)) != expected
                for word in support
            ):
                raise ValueError("collar readout is malformed or ambiguous")


def admit_collar(seed: int, anchor: int, path: Path | None = None) -> AdmittedCollar:
    """Read an exact reviewed record, then validate its audit coordinates."""
    if (
        type(seed) is not int
        or seed != 1
        or type(anchor) is not int
        or anchor not in _REVIEWED
    ):
        raise ValueError("no reviewed cut-415 collar for this seed and anchor")
    if path is None:
        path = Path(__file__).with_name("data") / f"rev10_cut415_{anchor}.json"
    with path.open("rb") as stream:
        raw = stream.read(_RECORD_LIMIT + 1)
    digest = sha256(raw).hexdigest()
    if len(raw) > _RECORD_LIMIT or digest != _REVIEWED[anchor]:
        raise ValueError("collar record differs from the reviewed source and anchor")

    # The exact digest is an allowlist of already reviewed research records.
    # This verifier does not admit arbitrary JSON or issue physical sources.
    record = cast(CollarRecord, json.loads(raw))
    aperture = record["aperture_lsd"]
    upper = record["upper_edge"]
    # Both reviewed anchors are phase zero on the seed-1 C0 width clock.
    if (
        record["schema"] != "2rev10-cut415-collar-v1"
        or (record["seed"], record["anchor"], record["width"])
        != (seed, anchor, anchor // 2)
        or not _digits(aperture, _LOWER_WIDTH + _COLLAR_WIDTH)
        or not _digits(upper, 2)
        or record["phase"] != 0
        or edge_phase(
            (int(upper[0]), int(upper[1])), (int(aperture[1]), int(aperture[0]))
        )
        != 0
        or (record["entry_blocks"], record["lower_blocks"], record["return_blocks"])
        != (_LOWER_BLOCKS, _LOWER_BLOCKS, _RETURN_BLOCKS)
    ):
        raise ValueError("invalid cut-415 physical source, width or clock")
    lanes = record["lower_lanes_lsd"]
    if (
        len(lanes) != 3
        or any(not _digits(lane, _LOWER_BLOCKS) for lane in lanes)
        or "".join(lane[0] for lane in lanes)
        != aperture[_LOWER_WIDTH - 3 : _LOWER_WIDTH]
        or primitive_period(tuple(zip(*lanes, strict=True)))[0] != _LOWER_BLOCKS
    ):
        raise ValueError("lower clock is not primitive or does not receive the source")
    for guard in (
        record["entry_support"],
        record["one_return_support"],
        record["two_return_image"],
    ):
        _check_guard(guard)
    _check_readouts(record)
    return AdmittedCollar(record, digest)

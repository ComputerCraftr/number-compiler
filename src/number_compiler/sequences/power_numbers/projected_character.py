"""Bounded decoding and replay for projected multiplicative characters."""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from importlib.resources import files
from typing import Generic, TypeVar

from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

_Coordinate = TypeVar("_Coordinate")
_Kind = TypeVar("_Kind")


def read_certificate(asset: str, max_bytes: int) -> bytes | None:
    """Read at most one extra byte so the decoder can reject an oversized asset."""
    try:
        with files("number_compiler").joinpath(asset).open("rb") as stream:
            return stream.read(max_bytes + 1)
    except (ModuleNotFoundError, OSError):
        return None


def _unique_fields(items: list[tuple[str, object]]) -> dict[str, object]:
    record = dict(items)
    if len(record) != len(items):
        raise ValueError("duplicate certificate field")
    return record


def decode_certificate(
    payload: bytes, *, max_bytes: int, keys: set[str]
) -> Mapping[str, object]:
    if type(payload) is not bytes or not 0 < len(payload) <= max_bytes:
        raise ValueError("invalid bounded certificate payload")
    try:
        decoded: object = json.loads(payload, object_pairs_hook=_unique_fields)
    except (ValueError, RecursionError) as error:
        raise ValueError("malformed certificate") from error
    record = string_keyed_mapping(decoded)
    if record is None or record.keys() != keys:
        raise ValueError("unexpected certificate fields")
    return record


def projection_modulus(precision: int, order_bits: int) -> int | None:
    """Admit only a strict 2-primary projection, which erases the sign."""
    if not 1 <= precision < order_bits:
        return None
    return 1 << precision


def half_contradiction(residue: int, modulus: int) -> bool:
    return residue % modulus == modulus // 2


@dataclass(frozen=True, slots=True)
class CharacterRow(Generic[_Coordinate, _Kind]):
    weight: int
    kind: _Kind
    right: int
    terms: tuple[tuple[_Coordinate, int], ...]


def replay_half_contradiction(
    rows: Iterable[CharacterRow[_Coordinate, _Kind]],
    modulus: int,
    verify: Callable[[CharacterRow[_Coordinate, _Kind]], bool],
) -> bool:
    """Check source relations and sum their sparse weighted congruences."""
    coordinates: dict[_Coordinate, int] = {}
    right = 0
    for row in rows:
        if not 0 < row.weight < modulus or not 0 <= row.right < modulus:
            return False
        if not verify(row):
            return False
        for coordinate, exponent in row.terms:
            total = coordinates.get(coordinate, 0) + row.weight * exponent
            coordinates[coordinate] = total % modulus
        right = (right + row.weight * row.right) % modulus
    return half_contradiction(right, modulus) and not any(coordinates.values())

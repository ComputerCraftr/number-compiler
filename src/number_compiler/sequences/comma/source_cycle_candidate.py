"""Decode and exercise an untrusted source-cycle proposal.

Parsing and local writer comparisons do not grant runtime admission. The
production registry must bind exact native-export bytes and the complete
source, ordering, rejection and writer correspondence theorems first.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from typing import Final, Literal

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_dictionary,
    is_object_list,
)
from number_compiler.sequences.comma.artifact_json import (
    decode_future_candidate_json,
)
from number_compiler.sequences.comma.source_sector_candidate import PhysicalFragment

CYCLE_SCHEMA: Final[str] = "comma-source-cycle-v4"
CYCLE_SIZE: Final = 314
_PERIOD: Final = 924
_ROW_FIELDS: Final = frozenset(
    {"kind", "digit", "phase", "crossings", "fork", "selected"}
)


@dataclass(frozen=True, slots=True)
class SourceCycleRow:
    kind: Literal["N", "Z"]
    digit: int
    phase: int
    crossings: int
    fork: int
    selected: Literal["N", "Z"]

    @property
    def key(self) -> tuple[str, int, int]:
        return self.kind, self.digit, self.phase


@dataclass(frozen=True, slots=True)
class SourceCycleCandidate:
    """Structurally validated candidate; never an authority or admission."""

    rows: tuple[SourceCycleRow, ...]
    artifact_sha256: str


def _integer(value: object, name: str, lower: int, upper: int) -> int:
    if type(value) is not int or not lower <= value <= upper:
        raise ValueError(f"cycle {name} is outside its exact range")
    return value


def _parse_row(raw: object) -> SourceCycleRow:
    if (
        not is_object_dictionary(raw)
        or type(raw) is not dict
        or frozenset(raw) != _ROW_FIELDS
    ):
        raise ValueError("source-cycle row shape changed")
    kind, selected = raw["kind"], raw["selected"]
    if type(kind) is not str or kind not in ("N", "Z"):
        raise ValueError("source-cycle boundary kind is invalid")
    if type(selected) is not str or selected not in ("N", "Z"):
        raise ValueError("source-cycle selected slot is invalid")
    return SourceCycleRow(
        "N" if kind == "N" else "Z",
        _integer(raw["digit"], "digit", 2, 9),
        _integer(raw["phase"], "phase", 0, _PERIOD - 1),
        _integer(raw["crossings"], "crossings", 0, _PERIOD),
        _integer(raw["fork"], "fork", 2, 9),
        "N" if selected == "N" else "Z",
    )


def parse_source_cycle_fork_prefix(
    payload: bytes,
) -> tuple[SourceCycleRow, SourceCycleRow]:
    """Decode only the first authenticated action and its selected successor.

    The indexed block digest authenticates the complete canonical cycle bytes.
    This reader allocates only the two rows needed at the first post-fork cut.
    """
    if type(payload) is not bytes:
        raise TypeError("source-cycle prefix must be bytes")
    header = f'{{"schema":"{CYCLE_SCHEMA}","origin":["N",2,10],"rows":['
    text = payload.decode("utf-8")
    if not text.startswith(header):
        raise ValueError("source-cycle prefix has a different canonical origin")
    decoder = json.JSONDecoder()
    first_raw, offset = decoder.raw_decode(text, len(header))
    if offset >= len(text) or text[offset] != ",":
        raise ValueError("source-cycle prefix has no selected successor")
    second_raw, _ = decoder.raw_decode(text, offset + 1)
    first, second = _parse_row(first_raw), _parse_row(second_raw)
    if first.key != ("N", 2, 10):
        raise ValueError("source-cycle does not begin at its origin")
    if (first.selected, first.fork, (first.phase + first.crossings) % _PERIOD) != (
        second.kind,
        second.digit,
        second.phase,
    ):
        raise ValueError("source-cycle selected successor does not match")
    return first, second


def parse_source_cycle_candidate(payload: bytes) -> SourceCycleCandidate:
    """Check the exact immutable cycle shape and every ordered adjacency."""
    record = decode_future_candidate_json(payload)
    if set(record) != {"schema", "origin", "rows"} or record["schema"] != CYCLE_SCHEMA:
        raise ValueError("unsupported source-cycle schema")
    origin = record["origin"]
    if (
        not is_object_list(origin)
        or len(origin) != 3
        or type(origin[0]) is not str
        or type(origin[1]) is not int
        or type(origin[2]) is not int
        or origin != ["N", 2, 10]
    ):
        raise ValueError("source-cycle origin changed")
    raw_rows = record["rows"]
    if not is_object_list(raw_rows) or len(raw_rows) != CYCLE_SIZE:
        raise ValueError("source-cycle must contain exactly 314 rows")
    rows: list[SourceCycleRow] = []
    keys: set[tuple[str, int, int]] = set()
    for raw in raw_rows:
        row = _parse_row(raw)
        if row.key in keys:
            raise ValueError("source-cycle repeats a boundary state")
        keys.add(row.key)
        rows.append(row)
    if rows[0].key != ("N", 2, 10):
        raise ValueError("source-cycle does not begin at its origin")
    for index, row in enumerate(rows):
        following = rows[(index + 1) % len(rows)]
        expected = (row.selected, row.fork, (row.phase + row.crossings) % _PERIOD)
        if following.key != expected:
            raise ValueError("source-cycle ordered child or phase does not match")
    if sum(row.crossings for row in rows) != _PERIOD:
        raise ValueError("source-cycle does not wrap exactly once")
    encoded = {
        "schema": CYCLE_SCHEMA,
        "origin": ["N", 2, 10],
        "rows": [
            {
                "kind": row.kind,
                "digit": row.digit,
                "phase": row.phase,
                "crossings": row.crossings,
                "fork": row.fork,
                "selected": row.selected,
            }
            for row in rows
        ],
    }
    canonical = (
        json.dumps(encoded, separators=(",", ":"), ensure_ascii=True) + "\n"
    ).encode("ascii")
    if canonical != payload:
        raise ValueError("source-cycle payload is not canonical")
    return SourceCycleCandidate(tuple(rows), sha256(payload).hexdigest())


def source20_cycle_nth_candidate(
    cycle: SourceCycleCandidate,
    index: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Callable[[PhysicalFragment | None, int], None] | None = None,
) -> int:
    """Evaluate a zero-based candidate; this does not authorize public output."""
    from number_compiler.sequences.comma.physical_writer_candidate import (
        PhysicalStop,
        physical_first_stop,
        source20_first_stop,
    )

    if type(cycle) is not SourceCycleCandidate:
        raise TypeError("source-cycle query requires its exact candidate type")
    if type(index) is not int or index < 0:
        raise ValueError("source-cycle index must be a nonnegative integer")
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("source-cycle query needs work and bit chargers")
    if visit is not None and not callable(visit):
        raise TypeError("source-cycle query needs a callable visitor")
    first = source20_first_stop(charge_work=charge_work, charge_bits=charge_bits)
    if first.fork_digit != 2 or first.exponent != 10:
        raise ValueError("source20 first Fork does not match its candidate")

    def observe_cut(writer: PhysicalStop, offset: int) -> int | None:
        if offset <= writer.duration:
            if visit is not None:
                writer.visit_prefix(offset, visit)
            return writer.at(offset, charge_work=charge_work, charge_bits=charge_bits)
        if visit is not None:
            writer.visit_prefix(writer.duration, visit)
            visit(None, 1)
        return None

    found = observe_cut(first, index)
    if found is not None:
        return found
    index -= first.duration + 1
    position = 0
    exponent = 10
    while True:
        charge_work(1)
        charge_bits(index.bit_length() + exponent.bit_length() + 1)
        row = cycle.rows[position]
        if exponent % _PERIOD != row.phase:
            raise ValueError("source-cycle physical phase changed")
        writer = physical_first_stop(
            row.kind,
            row.digit,
            exponent,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        if (
            writer.fork_digit != row.fork
            or writer.elapsed_decades != row.crossings
            or writer.exponent != exponent + row.crossings
        ):
            raise ValueError("source-cycle candidate differs from physical first stop")
        found = observe_cut(writer, index)
        if found is not None:
            return found
        index -= writer.duration + 1
        exponent = writer.exponent
        position = (position + 1) % len(cycle.rows)

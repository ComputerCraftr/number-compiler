"""Exact coordinates and refusal boundaries for staged Seed 196 rails."""

import hashlib
import json

import pytest

from number_compiler.sequences.double_reverse.certified_seed196_rail import (
    decode_export,
    load_registered,
)
from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    reverse_double_digits,
)


def literal_rows() -> dict[int, tuple[int, ...]]:
    row: tuple[int, ...] = (6, 9, 1)
    result: dict[int, tuple[int, ...]] = {}
    for tick in range(3785):
        if tick >= 3005:
            result[tick] = row
        if tick < 3784:
            row = reverse_double_digits(row)
    return result


@pytest.mark.parametrize(
    ("cut", "entry", "period"), ((151, 3005, 384), (152, 3016, 768))
)
def test_registered_schema_coordinates_and_predecessor(
    cut: int, entry: int, period: int
) -> None:
    rows = literal_rows()
    births = "".join(str(len(rows[t + 1]) - len(rows[t])) for t in range(3005, 3773))
    digits = "".join(
        str(rows[t][cut - 1] if t % 2 else rows[t][-cut])
        for t in range(entry, entry + period)
    )
    payload = json.dumps(
        {
            "schema": 1,
            "source_seed": 196,
            "rail": "complementary",
            "cut": cut,
            "entry_tick": entry,
            "period": period,
            "width_origin": 3005,
            "width": 1501,
            "births": births,
            "digits": digits,
        },
        separators=(",", ":"),
    ).encode()
    digest = hashlib.sha256(payload).hexdigest()
    rail = decode_export(payload, cut, digest)
    for tick in range(entry, entry + period):
        row = rows[tick]
        pos = len(row) - cut if tick % 2 == 0 else cut - 1
        expected = row[pos]
        assert rail.lookup(196, tick, pos) == expected
        assert rail.lookup(89, tick + 1, pos) == expected
        assert rail.lookup(196, tick, pos + 1) is None
    assert rail.lookup(196, entry - 1, 0) is None
    assert rail.lookup(89, entry, 0) is None
    assert rail.lookup(195, entry, 0) is None
    with pytest.raises(ValueError):
        decode_export(payload + b" ", cut, digest)
    with pytest.raises(ValueError):
        decode_export(payload, 152 if cut == 151 else 151, digest)


def test_missing_export_never_admits(
    monkeypatch: pytest.MonkeyPatch, tmp_path: object
) -> None:
    from pathlib import Path

    import number_compiler.sequences.double_reverse.certified_seed196_rail as guard

    assert isinstance(tmp_path, Path)

    def missing_package(_package: str) -> Path:
        return tmp_path

    monkeypatch.setattr(guard, "files", missing_package)
    load_registered.cache_clear()
    assert load_registered(151) is None
    assert load_registered(152) is None
    load_registered.cache_clear()

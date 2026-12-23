"""Single-digit rails authenticated by registered Isabelle exports."""

from __future__ import annotations

import json
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from importlib.resources import files
from typing import Final, cast

# These values are independently reproduced candidates. Release acceptance
# must compare each packaged file with the matching Isabelle export.
_RAILS: Final = {
    151: (
        3005,
        384,
        "09b6070aacf564d8ea87236a0d3f043c88eaf5229b07bea74a1f4c4459d8da8d",
    ),
    152: (
        3016,
        768,
        "4bb7fca8d6c9ba1b33686abdc49f5f30c7f45d3039be455c9b0bb9b0a625554a",
    ),
}


def registered_digest(cut: int) -> str:
    """Return the proof-export digest pinned for a supported source cut."""
    return _RAILS[cut][2]


@dataclass(frozen=True)
class Seed196Rail:
    cut: int
    entry: int
    period: int
    births: str
    digits: str

    def lookup(self, seed: int, tick: int, position: int) -> int | None:
        if seed not in (89, 196) or position < 0:
            return None
        source_tick = tick - (seed == 89)
        if source_tick < self.entry:
            return None
        cycles, phase = divmod(source_tick - 3005, 768)
        width = 1501 + cycles * self.births.count("1") + self.births[:phase].count("1")
        # The predecessor's reflected rail is the source's complementary rail.
        expected = width - self.cut if source_tick % 2 == 0 else self.cut - 1
        if position != expected:
            return None
        return int(self.digits[(source_tick - self.entry) % self.period])


def decode_export(payload: bytes, cut: int, registered_sha256: str) -> Seed196Rail:
    if sha256(payload).hexdigest() != registered_sha256 or cut not in _RAILS:
        raise ValueError("unregistered Seed 196 rail export")
    try:
        raw: object = json.loads(payload)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid Seed 196 rail export") from exc
    entry, period, _ = _RAILS[cut]
    constants = {
        "schema": 1,
        "source_seed": 196,
        "rail": "complementary",
        "cut": cut,
        "entry_tick": entry,
        "period": period,
        "width_origin": 3005,
        "width": 1501,
    }
    if type(raw) is not dict:
        raise ValueError("invalid Seed 196 rail metadata")
    data = cast(dict[str, object], raw)
    if set(data) != {*constants, "births", "digits"} or any(
        type(data[k]) is not type(v) or data[k] != v for k, v in constants.items()
    ):
        raise ValueError("invalid Seed 196 rail metadata")
    births, digits = data["births"], data["digits"]
    if (
        type(births) is not str
        or len(births) != 768
        or set(births) - {"0", "1"}
        or type(digits) is not str
        or len(digits) != period
        or set(digits) - set("0123456789")
    ):
        raise ValueError("invalid Seed 196 rail words")
    return Seed196Rail(cut, entry, period, births, digits)


@lru_cache(maxsize=2)
def load_registered(cut: int) -> Seed196Rail | None:
    if cut not in _RAILS:
        return None
    asset = files("number_compiler.kernels").joinpath(
        f"double_reverse_seed196_cut{cut}_v1.json"
    )
    if not asset.is_file():
        return None
    return decode_export(asset.read_bytes(), cut, _RAILS[cut][2])

"""Admission of the registered single-cut Isabelle export.

Missing or unregistered assets never issue digits.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from importlib.resources import files
from typing import Final, cast

_EXPORT: Final = "double_reverse_seed1_cut109_v1.json"
CUT109_SHA256: Final = (
    "c8c68a617ba41838dce09d6bd304670786ba1f3ee5c31d35b77f2c2bd10b2a60"
)


@dataclass(frozen=True)
class CertifiedRail:
    births: str
    digits: str

    def lookup(self, seed: int, tick: int, position: int) -> int | None:
        if seed != 1 or tick < 2224 or position < 0:
            return None
        elapsed = tick - 2224
        cycles, phase = divmod(elapsed, 576)
        width = 1112 + cycles * self.births.count("1") + self.births[:phase].count("1")
        expected = width - 109 if tick % 2 == 0 else 108
        if position != expected:
            return None
        return int(self.digits[phase])


def decode_export(payload: bytes, registered_sha256: str) -> CertifiedRail:
    if sha256(payload).hexdigest() != registered_sha256:
        raise ValueError("unregistered seed 1 cut 109 export")
    try:
        raw: object = json.loads(payload)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid seed 1 cut 109 export") from exc
    constants = {
        "schema": 1,
        "seed": 1,
        "rail": "complementary",
        "cut": 109,
        "entry_tick": 2224,
        "phase_origin": 2224,
        "coordinates": "one_based_msd_even_lsd_odd",
        "width": 1112,
        "period": 576,
    }
    if type(raw) is not dict:
        raise ValueError("invalid seed 1 cut 109 export fields")
    data = cast(dict[str, object], raw)
    if set(data) != {*constants, "births", "digits"}:
        raise ValueError("invalid seed 1 cut 109 export fields")
    if any(type(data[k]) is not type(v) or data[k] != v for k, v in constants.items()):
        raise ValueError("invalid seed 1 cut 109 export metadata")
    births, digits = data["births"], data["digits"]
    if (
        type(births) is not str
        or len(births) != 576
        or set(births) - {"0", "1"}
        or type(digits) is not str
        or len(digits) != 576
        or set(digits) - set("0123456789")
    ):
        raise ValueError("invalid seed 1 cut 109 export words")
    return CertifiedRail(births, digits)


@lru_cache(maxsize=1)
def load_registered() -> CertifiedRail | None:
    asset = files("number_compiler.kernels").joinpath(_EXPORT)
    if not asset.is_file():
        return None
    return decode_export(asset.read_bytes(), CUT109_SHA256)

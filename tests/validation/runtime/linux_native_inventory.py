"""Check installed native modules and a public predecessor route in Linux."""

from __future__ import annotations

import importlib.util
import json
import sys
import sysconfig

from number_compiler.kernels._native_build import EXTENSION_FLAGS
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import fermat as keys
from number_compiler.sequences.power_numbers.predecessor_source import (
    predecessor_source,
)
from number_compiler.sequences.power_numbers.predecessor_tiles import (
    PredecessorTileReader,
)

_EXPECTED = frozenset(
    {
        "_reverse_quotients",
        "_reflected_multiply",
        "_cf_continuant",
        "_collatz_carry",
        "_prime_count",
        "_comma_decimal",
        "_power_quotient_tile",
    }
)


def literal_predecessor() -> int:
    numerator = 1 | (1 << 256) | (1 << (5 * 256))
    divisor = 1 | (1 << 1) | (1 << 5)
    quotient = 0
    while numerator.bit_length() > 5:
        place = numerator.bit_length() - 6
        quotient |= 1 << place
        numerator ^= divisor << place
    if numerator:
        raise ValueError("literal predecessor has a remainder")
    return quotient


def inventory(mode: str) -> dict[str, object]:
    if mode not in ("native", "pure") or frozenset(EXTENSION_FLAGS) != _EXPECTED:
        raise ValueError("unknown mode or changed extension inventory")
    modules = {
        extension: importlib.util.find_spec("number_compiler.kernels." + extension)
        is not None
        for extension in sorted(_EXPECTED)
    }
    if any(present != (mode == "native") for present in modules.values()):
        raise ValueError("installed extension inventory differs from requested mode")
    source = predecessor_source(5, 1, k=8)
    ledger = ResourceLedger(10000, 10000)
    with PredecessorTileReader(source, ledger) as reader:
        band = reader.read_band(225, 64)
        if band != (literal_predecessor() >> 225) & ((1 << 64) - 1):
            raise ValueError("predecessor read differs from literal arithmetic")
        calls = ledger.counters.get(keys.FERMAT_PREDECESSOR_NATIVE_CALLS, 0)
    if calls != (1 if mode == "native" else 0):
        raise ValueError("predecessor native dispatch count differs")
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not isinstance(suffix, str) or not suffix:
        raise ValueError("installed Python has no extension suffix")
    return {
        "mode": mode,
        "extensions": modules,
        "native_calls": calls,
        "extension_suffix": suffix,
    }


def main() -> None:
    if len(sys.argv) != 2:
        raise ValueError("expected exactly one wheel mode")
    print(json.dumps(inventory(sys.argv[1]), sort_keys=True))


if __name__ == "__main__":
    main()

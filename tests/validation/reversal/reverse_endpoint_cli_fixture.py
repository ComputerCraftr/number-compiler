"""Run one benchmark route with its explicit reversal threshold override."""

from __future__ import annotations

import sys


def main() -> int:
    route = sys.argv.pop(1)
    if route in ("cone", "packed_h"):
        from number_compiler.arithmetic.carry import reflected_h_power

        object.__setattr__(
            reflected_h_power,
            "_PACKED_H2_MIN_GENERATION",
            256 if route == "packed_h" else None,
        )
    elif route in ("nibble", "bitplane"):
        from number_compiler.sequences.five_reverse import term

        object.__setattr__(
            term, "_BITPLANE_MIN_STEPS", 4096 if route == "bitplane" else None
        )
    else:
        raise ValueError("unknown reversal benchmark route")
    from number_compiler.api.cli import main as cli_main

    return cli_main(sys.argv[1:])


if __name__ == "__main__":
    raise SystemExit(main())

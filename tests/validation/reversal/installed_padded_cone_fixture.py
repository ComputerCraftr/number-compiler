"""Profile the installed CLI's padded cone route without changing its result."""

from __future__ import annotations

import json
import sys
from importlib.metadata import distribution
from pathlib import Path
from types import FrameType


def main() -> int:
    import number_compiler
    from number_compiler.arithmetic.automata.temporal_cone import CarrySpacetimePower
    from number_compiler.arithmetic.carry import reflected_h_power

    dist = distribution("number-compiler")
    assert dist.files is not None
    owned = {Path(str(dist.locate_file(item))).resolve() for item in dist.files}
    assert number_compiler.__file__ is not None
    assert Path(number_compiler.__file__).resolve() in owned
    (entry,) = dist.entry_points.select(group="console_scripts", name="number-compiler")
    run = entry.load()
    codes = {
        "padded_slp": reflected_h_power._padded_h_execute_slp.__code__,
        "padded_scalar": reflected_h_power._padded_h_execute.__code__,
        "advance_blocks": CarrySpacetimePower.advance_blocks_slp.__code__,
    }
    counts = dict.fromkeys(codes, 0)

    def profile(frame: FrameType, event: str, _arg: object) -> None:
        if event == "call":
            for name, code in codes.items():
                if frame.f_code is code:
                    counts[name] += 1

    sys.setprofile(profile)
    try:
        return int(run(sys.argv[1:]))
    finally:
        sys.setprofile(None)
        print("PADDED_CONE_WORK", json.dumps(counts, sort_keys=True), file=sys.stderr)


if __name__ == "__main__":
    raise SystemExit(main())

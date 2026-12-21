"""Observe the installed CLI and its native strip receipts without forcing geometry."""

from __future__ import annotations

import json
import sys
from importlib.metadata import distribution
from types import FrameType


def main() -> int:
    from number_compiler.arithmetic.carry.rev10_macro_receipt import record_macro_work

    receipts: list[int] = []
    code = record_macro_work.__code__

    def profile(frame: FrameType, event: str, _arg: object) -> None:
        if event == "return" and frame.f_code is code:
            counts = frame.f_locals["counts"]
            receipts.append(counts[30] if len(counts) == 31 else 0)

    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    sys.setprofile(profile)
    try:
        return int(run(sys.argv[1:]))
    finally:
        sys.setprofile(None)
        print("ZERO_STRIP_RECEIPTS", json.dumps(receipts), file=sys.stderr)


if __name__ == "__main__":
    raise SystemExit(main())

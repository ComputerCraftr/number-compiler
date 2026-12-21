"""Probe a caller-selected six-side action in an isolated installed wheel."""

import json
import sys
from importlib.metadata import distribution
from pathlib import Path

from number_compiler.arithmetic.carry.native_reverse_actions import diagonal_endpoint
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.native_reverse import (
    NATIVE_ZERO_STRIP_ACTIONS,
)


def main() -> None:
    mode, multiplier_text, enabled = sys.argv[1:]
    multiplier = int(multiplier_text)
    import number_compiler

    dist = distribution("number-compiler")
    assert dist.files is not None
    owned = {Path(str(dist.locate_file(item))).resolve() for item in dist.files}
    assert number_compiler.__file__ is not None
    assert Path(number_compiler.__file__).resolve() in owned
    seed = 19673482
    ticks = 512
    expected = seed
    for _ in range(ticks):
        expected = multiplier * int(str(expected)[::-1])
    ledger = ResourceLedger()
    owner = ledger.register("installed explicit geometry", "scratch")
    try:
        seen: list[tuple[int, int]] = []

        def receive(digits: str, work: object) -> str:
            seen.append((ledger.nodes, ledger.entries))
            return digits

        result = diagonal_endpoint(
            ledger, owner, seed, multiplier, ticks, 4096, receive, tile_side=6
        )
        count = ledger.counters.get(NATIVE_ZERO_STRIP_ACTIONS, 0)
        if mode == "native":
            assert result == str(expected)
            assert seen and seen[0][0] > 0 and seen[0][1] > 0
            assert (count > 0) == (enabled == "1")
        else:
            assert result is None and not seen and count == 0
        assert ledger.nodes == ledger.entries == 0
        assert (
            diagonal_endpoint(
                ledger, owner, seed, multiplier, ticks, 16, receive, tile_side=6
            )
            is None
        )
        assert ledger.nodes == ledger.entries == 0
        print(
            json.dumps(
                {
                    "mode": mode,
                    "multiplier": multiplier,
                    "ticks": ticks,
                    "enabled": enabled,
                    "reset_actions": count,
                    "admitted": result is not None,
                    "value": str(expected),
                }
            )
        )
    finally:
        ledger.mark_disposed(owner)


if __name__ == "__main__":
    main()

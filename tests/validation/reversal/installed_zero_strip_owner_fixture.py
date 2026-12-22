"""Check installed cone dispatch for default CLI and explicit six-side geometry."""

from __future__ import annotations

import json
import sys
from importlib.metadata import Distribution, distribution
from pathlib import Path
from types import FrameType, FunctionType


def profile_cli(dist: Distribution) -> int:
    from number_compiler.arithmetic.automata.temporal_cone import CarrySpacetimePower
    from number_compiler.arithmetic.carry import reflected_h_power

    (entry,) = dist.entry_points.select(group="console_scripts", name="number-compiler")
    run = entry.load()

    def probe(name: str) -> FunctionType:
        fn = vars(reflected_h_power)[name]
        if not isinstance(fn, FunctionType):
            raise TypeError(f"missing installed probe target {name}")
        return fn

    codes = {
        "padded_slp": probe("_padded_h_execute_slp").__code__,
        "padded_scalar": probe("_padded_h_execute").__code__,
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


def selected_geometry() -> None:
    from number_compiler.arithmetic.carry.native_reverse_actions import (
        diagonal_endpoint,
    )
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.resources.metric_keys.native_reverse import (
        NATIVE_ZERO_STRIP_ACTIONS,
    )

    mode, multiplier_text, enabled = sys.argv[1:]
    multiplier = int(multiplier_text)
    seed = 19673482
    ticks = 512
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
            assert result is not None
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
                    "value": result,
                }
            )
        )
    finally:
        ledger.mark_disposed(owner)


def main() -> int:
    import number_compiler

    dist = distribution("number-compiler")
    package = number_compiler.__file__
    assert package and dist.files
    if not any(
        Path(item.locate()).resolve() == Path(package).resolve() for item in dist.files
    ):
        raise RuntimeError("probe imported a foreign package")
    if sys.argv[1] in ("native", "pure"):
        selected_geometry()
        return 0
    return profile_cli(dist)


if __name__ == "__main__":
    raise SystemExit(main())

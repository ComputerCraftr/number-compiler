"""Exercise the installed selected-width entry with literal physical controls."""

from __future__ import annotations

import json
import os
import platform
import sys
from contextlib import redirect_stdout
from importlib.metadata import distribution
from io import StringIO
from time import perf_counter_ns
from types import FrameType

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def literal_birth(seed: int, ticks: int) -> int:
    """Compute width births by actual physical integer steps."""
    total = 0
    for _ in range(ticks):
        following = 5 * int(str(seed)[::-1])
        total += int(len(str(following)) > len(str(seed)))
        seed = following
    return total % 9


def main() -> int:
    mode, enabled = sys.argv[1:]
    if enabled == "on":
        os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
        os.environ["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH"] = "1"
    else:
        os.environ.pop("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", None)
        os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH", None)
    seed = int(("512966670" + "3" * 25 + "1" * 35)[::-1])
    expected = literal_birth(seed, 12)
    (entry_point,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    entry = entry_point.load()
    argv = [
        "5rev10",
        "--seed",
        str(seed),
        "--nth",
        "12",
        "--info",
        "arithmetic.hasse",
        "--hasse-channel",
        "birth",
        "--no-value",
        "--format",
        "json",
    ]
    calls = 0

    def profile(_frame: FrameType, event: str, arg: object) -> None:
        nonlocal calls
        if (
            event == "c_call"
            and getattr(arg, "__name__", "") == "advance_five_width_edges"
        ):
            calls += 1

    started = perf_counter_ns()
    output = StringIO()
    with redirect_stdout(output):
        sys.setprofile(profile)
        try:
            status = entry(argv)
        finally:
            sys.setprofile(None)
    elapsed = perf_counter_ns() - started
    result = json.loads(output.getvalue())["info"]["arithmetic.hasse"]
    from number_compiler.kernels import decimal_edge_platform_supported

    linux_x86 = sys.platform == "linux" and platform.machine().lower() in {
        "x86_64",
        "amd64",
    }
    admitted = (
        mode == "native"
        and enabled == "on"
        and (decimal_edge_platform_supported() or linux_x86)
    )
    assert status == (0 if admitted else 3)
    assert calls == int(admitted)
    cli_calls = calls
    if admitted:
        assert result["residue_mod9"] == expected
        assert result["physical_admission_steps"] == 12
        with FiveReverseTerm(seed, 0, max_steps=12, max_state_bits=4096) as term:
            selected = term.selected_pair_width(
                LucasPhaseDemand(12), WidthChannel.BIRTH
            )
            assert selected.residue_mod9 == expected
            counters = term.resource_ledger.counters
            assert 0 < counters["five_reverse_two_end_cells"] <= 648
            assert (
                len(str(seed))
                < counters["five_reverse_two_end_source_digits"]
                <= len(str(seed)) + 324
            )
    else:
        assert result["status"] == "unavailable"
        assert result["reason"] == "later selected width needs a closed source seam"
        assert result["physical_admission_steps"] == 0
    if mode == "native":
        # The first tick holds width. Its odd high face then emits low digit 5;
        # the second tick would grow beyond the fixed width and must refuse.
        from number_compiler.kernels import reflected_multiply_module

        module = reflected_multiply_module()
        assert module is not None
        packet = module.advance_five_width_edges(
            bytes([1] * 27), bytes([1] * 27), 100, 100
        )
        high, low, width, cells, examined, attempted, records, refusal = packet
        assert (width, cells, examined, attempted, refusal) == (100, 52, 3, 2, "width")
        assert len(records) == 1 and len(high) == len(low) == 26
        assert records[0][0:3] == (100, 100, 0)
        assert low[0] == 5

    # Both rejected inputs must fail before entering the native packet.
    changed = int(("512966671" + "3" * 25 + "1" * 35)[::-1])
    for source, bits in ((changed, 4096), (seed, seed.bit_length())):
        calls = 0
        with FiveReverseTerm(source, 0, max_steps=12, max_state_bits=bits) as term:
            sys.setprofile(profile)
            try:
                refused = term.selected_pair_width(
                    LucasPhaseDemand(12), WidthChannel.BIRTH
                )
            finally:
                sys.setprofile(None)
            assert refused.residue_mod9 is None
            assert calls == 0
    print(
        json.dumps(
            {
                "mode": mode,
                "enabled": enabled,
                "ffi_calls": cli_calls,
                "elapsed_ns": elapsed,
            }
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

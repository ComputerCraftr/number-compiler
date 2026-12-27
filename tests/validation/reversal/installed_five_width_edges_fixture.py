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


def literal_widths(seed: int, ticks: int) -> list[int]:
    """Include the original width at index zero."""
    widths = [len(str(seed))]
    for _ in range(ticks):
        seed = 5 * int(str(seed)[::-1])
        widths.append(len(str(seed)))
    return widths


def count_births(widths: list[int]) -> int:
    return sum(
        after > before for before, after in zip(widths, widths[1:], strict=False)
    )


def main() -> int:
    mode, enabled = sys.argv[1:]
    if enabled == "on":
        os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
        os.environ["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH"] = "1"
    else:
        os.environ.pop("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", None)
        os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_WIDTH", None)
    seed = int(("512966670" + "3" * 25 + "1" * 35)[::-1])
    expected = count_births(literal_widths(seed, 12)) % 9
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

    # Both longer demands use the same authenticated low wake and the same
    # first two high digits. Their later physical width streams differ.
    suffix = ("512966670" + "3" * 25)[::-1]
    sources = (int("1" * 100 + suffix), int("110" + "1" * 97 + suffix))
    assert str(sources[0])[:2] == str(sources[1])[:2] == "11"
    first_lap = literal_widths(sources[0], 12)
    assert first_lap == [
        134,
        135,
        136,
        136,
        136,
        137,
        138,
        137,
        137,
        138,
        139,
        139,
        138,
    ]
    for source, checkpoints, births in zip(
        sources, ((138, 140, 141), (138, 141, 142)), (11, 12), strict=True
    ):
        widths = literal_widths(source, 24)
        assert widths[:13] == first_lap
        assert tuple(widths[12::6]) == checkpoints
        assert count_births(widths) == births
        expected_birth = births % 9
        long_argv = argv.copy()
        long_argv[long_argv.index("--seed") + 1] = str(source)
        long_argv[long_argv.index("--nth") + 1] = "24"
        calls = 0
        long_output = StringIO()
        with redirect_stdout(long_output):
            sys.setprofile(profile)
            try:
                long_status = entry(long_argv)
            finally:
                sys.setprofile(None)
        long_result = json.loads(long_output.getvalue())["info"]["arithmetic.hasse"]
        assert long_status == (0 if admitted else 3)
        assert calls == int(admitted)
        if admitted:
            assert long_result["residue_mod9"] == expected_birth
            assert long_result["physical_admission_steps"] == 24
            assert long_result["physical_post_admission_steps"] == 0
            expected_cells = expected_scans = 0
            remaining = 51
            physical = source
            for _ in range(24):
                word = str(physical)
                zeros = len(word) - len(word.rstrip("0"))
                remaining -= zeros + 1
                expected_cells += 2 * remaining
                expected_scans += 2 * (zeros + 1)
                physical = 5 * int(word[::-1])
            with FiveReverseTerm(source, 0, max_steps=24, max_state_bits=4096) as term:
                selected = term.selected_pair_width(
                    LucasPhaseDemand(24), WidthChannel.BIRTH
                )
                assert selected.residue_mod9 == expected_birth
                assert selected.physical_admission_steps == 24
                counters = term.resource_ledger.counters
                assert counters["five_reverse_two_end_cells"] == expected_cells
                assert counters["five_reverse_two_end_source_digits"] == (
                    len(str(source)) + 2 * 51 + 9 + 26 + expected_scans
                )
        else:
            assert long_result["status"] == "unavailable"
            assert long_result["physical_admission_steps"] == 0

    # One clear sentinel is required after twelve pairs.  A shorter clear
    # face must decline before the native crossing on both installed wheels.
    for clearance in (23, 24, 25):
        source = int(("512966670" + "3" * clearance + "1" * 100)[::-1])
        calls = 0
        with FiveReverseTerm(source, 0, max_steps=24, max_state_bits=4096) as term:
            sys.setprofile(profile)
            try:
                observed = term.selected_pair_width(
                    LucasPhaseDemand(24), WidthChannel.BIRTH
                )
            finally:
                sys.setprofile(None)
        supported = admitted and clearance == 25
        assert calls == int(supported)
        if supported:
            assert observed.residue_mod9 == count_births(literal_widths(source, 24)) % 9
            assert observed.physical_admission_steps == 24
        else:
            assert observed.residue_mod9 is None
            assert observed.physical_admission_steps == 0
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

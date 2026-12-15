"""Cross-check installed finite windows and signed ports independently."""

import io
import json
import sys
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.sequences.antihydra import runtime
from number_compiler.sequences.antihydra.mahler_harmonic_ring import (
    MahlerFixedOddHarmonicRing,
)
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)


def first_empty(seed: int, limit: int) -> int | None:
    # Intersect the pullbacks of [0,1/2) on the original fractional coordinate.
    source, gain, offset, divisor = seed, 1, 0, 1
    top, scale = 1, 2
    for depth in range(1, limit + 1):
        offset = 3 * offset + (source & 1) * divisor
        source = (3 * source + 1) // 2
        gain *= 3
        divisor *= 2
        if offset * scale >= top * gain:
            return depth
        if (2 * offset + divisor) * scale < top * (2 * gain):
            top, scale = 2 * offset + divisor, 2 * gain
    return None


def cli_packet(ticks: int, name: str, *args: str) -> dict[str, object]:
    with redirect_stdout(io.StringIO()) as out:
        status = main(
            [
                "antihydra",
                "--nth",
                str(ticks),
                "--no-value",
                "--format",
                "json",
                "--info",
                name,
                *args,
            ]
        )
    assert status == 0
    packet: dict[str, object] = json.loads(out.getvalue())["info"][name]
    return packet


def verify_cli_dispatch() -> None:
    with patch.object(
        MahlerJointFutureAction, "split_window_index", side_effect=AssertionError
    ):
        with patch.object(
            MahlerFixedOddHarmonicRing, "from_source", side_effect=AssertionError
        ):
            point = cli_packet(
                0,
                "safety.ledger",
                "--safety-ledger-detail",
                "finite-safety",
                "--safety-horizon",
                "12",
                "--fractional-tail",
                "2/5",
            )
            from number_compiler.api.json_output import is_string_object_mapping

            views = point["views"]
            assert is_string_object_mapping(views)
            view = views["finite-safety"]
            assert is_string_object_mapping(view)
            value = view["value"]
            assert is_string_object_mapping(value)
            assert (
                value["first_unsafe_tick"],
                value["integer_endpoint"],
                value["fractional_endpoint"],
            ) == (2, 11, "1/10")
        cli_packet(3, "safety.ledger", "--safety-ledger-detail", "finite-guard")
        with patch.object(
            runtime.ArithmeticResult,
            "physical_borrow_span",
            autospec=True,
            side_effect=runtime.ArithmeticResult.physical_borrow_span,
        ) as issue:
            ports = cli_packet(
                9, "arithmetic.borrow-span", "--borrow-cut", "9", "--borrow-width", "3"
            )
            assert issue.call_count == 1
        assert (
            ports["raw_chunk"],
            ports["correction_chunk"],
            ports["physical_chunk"],
        ) == (2, 7, 3)
        assert (ports["borrow_in"], ports["borrow_out"]) == (0, 1)


def verify_positive_window() -> None:
    index = MahlerJointFutureAction.split_window_index(46, 22, max_words=50000)
    seeds = index.seeds(32, max_candidates=12000, max_nodes=400000)
    with (
        patch.object(NumberCompiler, "project", side_effect=AssertionError),
        patch.object(
            MahlerJointFutureAction,
            "split_window_index",
            wraps=MahlerJointFutureAction.split_window_index,
        ) as build,
    ):
        packet = cli_packet(46, "safety.seed-range", "--seed-bits", "32")
        assert build.call_count == 1
        assert packet["seeds"] == list(seeds)
    with patch.object(
        MahlerJointFutureAction, "split_window_index", side_effect=AssertionError
    ):
        count = cli_packet(46, "safety.seed-count", "--seed-bits", "32")
        assert count["positive_count"] == len(seeds) and "seeds" not in count
        assert count["window_tests"] == 18529
        assert (
            cli_packet(8, "safety.seed-count", "--seed-bits", "1")["positive_count"]
            == 0
        )
    assert len(seeds) == len(set(seeds)) == 11906
    last = (0, 0)
    ticks = 0
    for seed in seeds:
        failure = first_empty(seed, 76)
        assert failure is not None and 46 < failure <= 76
        last = max(last, (failure, seed))
        ticks += failure - 23
    exclusion = cli_packet(46, "safety.seed-exclusion", "--seed-bits", "32")
    jumps = exclusion.get("atlas_jumps")
    if isinstance(jumps, int):
        scalar = exclusion["scalar_steps"]
        assert isinstance(scalar, int) and 8 * jumps + scalar == ticks
        small = cli_packet(18, "safety.seed-exclusion", "--seed-bits", "12")
        assert small["atlas_setup"] == small["atlas_probes"] == 0
    else:
        assert exclusion["continuation_steps"] == ticks + 23 * len(seeds)
    assert last == (76, 3097089134)
    assert first_empty(1 << 32, 76) == 36
    assert index.seeds(31, max_candidates=12000) == tuple(
        s for s in seeds if s < 1 << 31
    )


def verify_blank_ports() -> None:
    for ticks in (0, 1, 2, 3, 9, 32, 96):
        result = runtime.AntihydraArithmeticTerm(ticks, shared_cache=False).result()
        height, balance, minimum = 8, 0, 0
        for _ in range(ticks):
            balance += -1 if height % 2 else 2
            minimum = min(minimum, balance)
            height = 3 * height // 2
        positions = (ticks + 2, 0, ticks, 3, ticks + 2)
        span = result.physical_borrow_span(positions, chunk_width=5, with_carries=True)
        assert (span.endpoint, span.balance, span.minimum) == (height, balance, minimum)
        physical = height * 10**ticks
        raw = 8 * 15**ticks
        correction = raw - physical
        assert tuple(c.position for c in span.frontier.cuts) == positions
        ports = positions + tuple(p + 5 for p in positions)
        for lane, multiplier, source in (
            (span.raw_carries, 15**ticks, 8),
            (span.correction_carries, 5**ticks, 3**ticks * 8 - (height << ticks)),
        ):
            assert lane is not None
            assert tuple((c.position, c.carry) for c in lane.cuts) == tuple(
                (p, (multiplier * (source % (1 << p)) >> p) & 31) for p in ports
            )
        for cut in span.frontier.cuts:
            p = cut.position
            assert cut.raw_chunk == (raw >> p) & 31
            assert cut.correction_chunk == (correction >> p) & 31
            assert cut.physical_chunk == (physical >> p) & 31
            assert cut.borrow_in == int(raw % (1 << p) < correction % (1 << p))
            assert cut.borrow_out == int(raw % (32 << p) < correction % (32 << p))
        guard = result.finite_safety_guard()
        assert guard.admitted_interval is not None
        assert guard.admitted_interval.empty == (ticks >= 2)


if __name__ == "__main__":
    assert Path(sys.prefix) in Path(runtime.__file__).parents
    verify_positive_window()
    verify_blank_ports()
    verify_cli_dispatch()

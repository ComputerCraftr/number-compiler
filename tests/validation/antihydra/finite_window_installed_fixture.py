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
    exits: list[tuple[int, int]] = []
    for seed in seeds:
        failure = first_empty(seed, 76)
        assert failure is not None and 46 < failure <= 76
        last = max(last, (failure, seed))
        exits.append((failure, seed))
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
    verify_masked_production(exits)
    verify_deeper_production(exits)
    assert index.seeds(31, max_candidates=12000) == tuple(
        s for s in seeds if s < 1 << 31
    )


def verify_deeper_production(exits: list[tuple[int, int]]) -> None:
    # The earlier complete B32/46 range bounds all B32/50 survivors.
    accepted = tuple(pair for pair in exits if pair[0] > 50)
    assert len(accepted) == 3657
    packet = cli_packet(
        50, "safety.seed-exclusion", "--seed-bits", "32", "--exit-limit", "190"
    )
    assert packet["positive_count"] == len(accepted)
    assert packet["first_exit"] == min(failure for failure, _ in accepted)
    latest = max(failure for failure, _ in accepted)
    assert packet["last_exit"] == latest
    assert packet["last_seed"] == min(
        seed for failure, seed in accepted if failure == latest
    )
    assert packet["unresolved"] == 0
    if "right_prefixes" in packet:
        setup = packet["kneading_setup"]
        assert isinstance(setup, int) and setup > 0


def verify_masked_production(exits: list[tuple[int, int]]) -> None:
    from number_compiler.kernels import native_continuant_module

    failures = tuple(pair for pair in exits if pair[1] < 1 << 28)
    last = max(failure for failure, _ in failures)
    expected_seed = min(seed for failure, seed in failures if failure == last)
    module = native_continuant_module()
    native = getattr(module, "mahler_range", None)
    if native is None:
        packet = cli_packet(
            46, "safety.seed-exclusion", "--seed-bits", "28", "--exit-limit", "190"
        )
        assert packet["continuation_steps"] == sum(failure for failure, _ in failures)
    else:
        assert module is not None
        with patch.object(module, "mahler_range", wraps=native) as dispatch:
            packet = cli_packet(
                46, "safety.seed-exclusion", "--seed-bits", "28", "--exit-limit", "190"
            )
            assert dispatch.call_count == 1
            assert dispatch.call_args.args[-1] == 6
        assert packet["split"] == 20
        prefix, occupied = packet["right_prefixes"], packet["occupied_buckets"]
        inspected, raw = packet["bucket_inspections"], packet["raw_hits"]
        scratch = packet["bucket_scratch_bytes"]
        jumps, scalar = packet["atlas_jumps"], packet["scalar_steps"]
        assert all(
            isinstance(v, int)
            for v in (prefix, occupied, inspected, raw, scratch, jumps, scalar)
        )
        assert isinstance(prefix, int) and prefix > 0
        assert isinstance(occupied, int) and occupied > 0
        assert isinstance(inspected, int) and isinstance(raw, int) and inspected >= raw
        assert isinstance(scratch, int) and scratch > 0
        assert (
            isinstance(packet["kneading_setup"], int) and packet["kneading_setup"] > 0
        )
        assert isinstance(jumps, int) and isinstance(scalar, int)
        assert 8 * jumps + scalar == sum(failure - 20 for failure, _ in failures)
    assert packet["positive_count"] == len(failures)
    assert packet["first_exit"] == min(failure for failure, _ in failures)
    assert (packet["last_exit"], packet["last_seed"], packet["unresolved"]) == (
        last,
        expected_seed,
        0,
    )


def verify_masked_native_window() -> None:
    from number_compiler.kernels import native_continuant_module
    from number_compiler.sequences.antihydra.mahler_split_window import (
        bounded_word_capacity,
    )

    module = native_continuant_module()
    native = getattr(module, "mahler_range", None)
    if native is None:
        return
    cases = [
        (bits, depth)
        for depth in (12, 13, 14, 18, 19, 22)
        for bits in sorted({depth // 2, min(depth - 6, depth // 2 + 3), depth - 6})
    ]
    cases.append((28, 46))
    for bits, depth in cases:
        split = (depth - 6) // 2
        limit = depth + 20
        flat_capacity, _ = bounded_word_capacity(depth, depth // 2, 1_000_000)
        mask_capacity, _ = bounded_word_capacity(depth - 6, split, 1_000_000)
        flat = native(bits, depth, limit, 1_000_000, flat_capacity)
        masked = native(bits, depth, limit, 1_000_000, mask_capacity, 6)
        assert len(flat) == 13 and len(masked) == 18
        assert (masked[17] > 0) is (mask_capacity >= 1000)
        assert tuple(masked[i] for i in (0, 4, 5, 6, 7)) == tuple(
            flat[i] for i in (0, 4, 5, 6, 7)
        )
        assert masked[13] == mask_capacity
        assert masked[14] >= masked[1]
        assert 0 < masked[15] <= min(masked[3], 2 * masked[2], 1 << (depth - bits))
        assert masked[16] > 0
        try:
            native(bits, depth, limit, masked[8] - 1, mask_capacity, 6)
        except ValueError:
            pass
        else:
            raise AssertionError("masked native work limit did not refuse")
        for bad in (mask_capacity - 1, mask_capacity + 1):
            try:
                native(bits, depth, limit, 1_000_000, bad, 6)
            except ValueError:
                pass
            else:
                raise AssertionError("masked native accepted foreign source capacity")
    for bits, depth in ((8, 12), (1, 7), (8, 40)):
        try:
            native(bits, depth, max(depth, 41), 1_000_000, 4, 6)
        except ValueError:
            pass
        else:
            raise AssertionError("masked native accepted unsupported geometry")
    for suffix in (-1, 0, 5, 7, True):
        try:
            native(8, 12, 32, 1_000_000, 4, suffix)
        except (TypeError, ValueError, OverflowError):
            pass
        else:
            raise AssertionError("masked native accepted invalid suffix geometry")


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
    verify_masked_native_window()
    verify_blank_ports()
    verify_cli_dispatch()

"""Cross-check installed finite windows and signed ports independently."""

import sys
from pathlib import Path

from number_compiler.sequences.antihydra import runtime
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


def verify_positive_window() -> None:
    index = MahlerJointFutureAction.split_window_index(46, 22, max_words=50000)
    seeds = index.seeds(32, max_candidates=12000, max_nodes=400000)
    assert len(seeds) == len(set(seeds)) == 11906
    last = (0, 0)
    for seed in seeds:
        failure = first_empty(seed, 76)
        assert failure is not None and 46 < failure <= 76
        last = max(last, (failure, seed))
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

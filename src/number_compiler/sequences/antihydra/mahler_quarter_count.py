"""Count strict finite seed windows without retaining either half table."""

from collections import deque
from collections.abc import Iterator

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger

from .mahler_quarter_stream import QuarterStats, quarter_half_stream
from .mahler_split_window import FiniteWord, bounded_word_capacity, finite_words


def _extended(
    stream: Iterator[tuple[int, FiniteWord]],
    modulus: int,
    apron: int,
    prefix: list[tuple[int, int]],
) -> Iterator[tuple[int, int]]:
    """Repeat just the initial apron beyond the wrap, preserving multiplicity."""
    for key, word in stream:
        if key < apron:
            prefix.append((key + modulus, word.innovation))
        yield key, word.innovation
    yield from prefix


def quarter_plan(
    bits: int, depth: int, max_work: int
) -> tuple[int, int, tuple[int, int, int, int], dict[int, int], int, int]:
    k = min(bits, depth // 2)
    m = depth - k
    lengths = (k // 2, k - k // 2, m // 2, m - m // 2)
    sizes: dict[int, int] = {}
    setup = 0
    for length in set(lengths):
        size, work = bounded_word_capacity(2 * length, length, max_work)
        sizes[length] = size
        setup += work
    a, b, c, d = (sizes[length] for length in lengths)
    pairs = a * b + c * d
    # One push, pop and strict splice per pair, including discarded pairs.
    charged = setup + 3 * pairs + a + b + c + d
    if charged > max_work:
        raise BlockContextBudgetExceeded("quarter merge exceeds --max-observer-terms")
    return k, m, lengths, sizes, setup, charged


def count_quarter_seeds(
    bits: int, depth: int, *, max_work: int, ledger: ResourceLedger
) -> dict[str, int]:
    """Intersect sorted half streams at the strict normalized fractional cut."""
    if (
        type(bits) is not int
        or type(depth) is not int
        or not 1 <= bits <= depth <= 4096
    ):
        raise ValueError("invalid finite seed range")
    if type(max_work) is not int or not 1 <= max_work <= 1_000_000:
        raise ValueError("invalid quarter work budget")
    k, m, lengths, sizes, setup, charged = quarter_plan(bits, depth, max_work)
    a, b, c, d = (sizes[length] for length in lengths)
    span = 1 << (bits - k)
    modulus = 1 << m
    # The right key is a bijective parity-word coordinate. At most span
    # distinct keys lie in a window. Reserve both the deque and wrap prefix.
    capacity = min(span, c * d)
    owner = ledger.register("mahler-quarter-count", "observer-scratch")
    nodes = 256 + (a + b + c + d) * (96 + depth // 4) + capacity * (36 + depth // 4)
    with ledger.reservation(owner, nodes=nodes):
        sources = {
            length: finite_words(length, size)[0] for length, size in sizes.items()
        }
        left_stats, right_stats = QuarterStats(), QuarterStats()
        left = quarter_half_stream(
            sources[lengths[0]],
            sources[lengths[1]],
            *lengths[:2],
            1 << depth,
            -pow(3, -k, 1 << depth),
            max_heap=a,
            max_pairs=a * b,
            stats=left_stats,
        )
        right = quarter_half_stream(
            sources[lengths[2]],
            sources[lengths[3]],
            *lengths[2:],
            modulus,
            pow(3, -depth, modulus),
            max_heap=c,
            max_pairs=c * d,
            stats=right_stats,
            key_shift=span - 1,
        )
        # v in [high-span+1,high] becomes v+span-1 in [high,high+span).
        prefix: list[tuple[int, int]] = []
        extended = _extended(right, modulus, span - 1, prefix)
        pending = next(extended, None)
        window: deque[tuple[int, int]] = deque()
        scanned = peak = count = 0
        gain = 3**m
        for u, word in left:
            high = u >> k
            while window and window[0][0] < high:
                window.popleft()
            while pending is not None and pending[0] < high + span:
                if pending[0] >= high:
                    window.append(pending)
                pending = next(extended, None)
            peak = max(peak, len(window))
            cutoff = (gain * word.upper - 1) >> (k + 1)
            if charged + scanned + len(window) > max_work:
                raise BlockContextBudgetExceeded(
                    "quarter inspections exceed --max-observer-terms"
                )
            scanned += len(window)
            for key, innovation in window:
                if innovation > cutoff:
                    continue
                seed = (u - ((key - span + 1) << k)) % (1 << depth)
                if seed >= 1 << bits:
                    raise ArithmeticError("quarter join escaped the seed window")
                if seed:
                    count += 1
        return dict(
            positive_count=count,
            setup_branches=setup,
            charged_units=charged + scanned,
            window_tests=scanned,
            peak_window=peak,
            wrap_entries=len(prefix),
            window_capacity=capacity,
            workspace_nodes=nodes,
            heap_capacity=a + c,
            heap_pushes=left_stats.heap_pushes + right_stats.heap_pushes,
            heap_pops=left_stats.heap_pops + right_stats.heap_pops,
            merged_pairs=left_stats.pairs + right_stats.pairs,
        )

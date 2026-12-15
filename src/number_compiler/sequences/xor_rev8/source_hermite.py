"""Pointed signed jets of already authenticated sparse octal source actions.

The two coordinates are the evaluation and first Hasse coefficient at -1
modulo 16. Translation, periodic width and protected contact transport are
used before opening a digit band. For contacts the admission law ensures
that the bit-disjoint high and carry-free low contributions add as integers;
this is not a general linearization of XOR over Z/16.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Callable

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger

from .anchored_chart import AnchoredXor2Source
from .contact import ContactSource
from .growing_cartier import GrowingCartierSource
from .padded_pair import PaddedEntrySource, PaddedPairSource
from .periodic_width import PeriodicWidthSource
from .translation import TranslationSource, motif_digit

_SOURCE_HERMITE_CALLS = "xor_rev8_source_hermite_calls"
_SOURCE_HERMITE_TERMS = "xor_rev8_source_hermite_terms"


def source_hermite(
    source: object,
    index: int,
    start: int,
    count: int,
    ledger: ResourceLedger,
    scratch: int,
) -> tuple[int, int] | None:
    """Contract a clipped demand or leave the existing receiver authoritative."""
    if isinstance(source, AnchoredXor2Source):
        if index < source.entry:
            raise ValueError("Hermite query precedes its source entry")
        index -= source.entry
        source = source.source
    if isinstance(source, GrowingCartierSource):
        from .growing_hermite import growing_hermite

        return growing_hermite(source, index, start, count, ledger, scratch)
    # Each wrapper certifies a two-step entry to its own successor.
    while isinstance(source, PaddedEntrySource) and index >= 2:
        if source.successor is None:
            return 0, 0
        index -= 2
        source = source.successor
    if not isinstance(
        source,
        (TranslationSource, PeriodicWidthSource, ContactSource, PaddedPairSource),
    ):
        return None
    if isinstance(source, PaddedPairSource) and source.width <= 2 * (
        len(source.frame) + 2
    ):
        return None  # a dense fixed chart has no punctured interior
    if index < 0 or start < 0 or count < 1:
        raise ValueError("invalid pointed octal demand")
    stop = start + count
    a = b = work = 0

    def add(position: int, digit: int) -> None:
        nonlocal a, b, work
        if start <= position < stop:
            off = position - start
            value = -digit if off & 1 else digit
            a = (a + value) & 15
            b = (b - off * value) & 15
            work += 1

    def progression(first: int, step: int, size: int, digit: int) -> None:
        """Contract the geometric jet and its derivative without visiting sites."""
        nonlocal a, b, work
        if step < 0:
            first += step * (size - 1)
            step = -step
        lo = max(0, -((first - start) // step))
        hi = min(size, -((first - stop) // step))
        n = max(0, hi - lo)
        if not n:
            return
        p = first + step * lo - start
        sign = -1 if p & 1 else 1
        if step & 1:
            s = n & 1
            t = n // 2 if n & 1 else -(n // 2)
        else:
            s, t = n, n * (n - 1) // 2
        a = (a + digit * sign * s) & 15
        b = (b - digit * sign * (p * s + step * t)) & 15
        work += 1

    def positions(
        xs: tuple[int, ...] | range, origin: int, step: int, digit: int
    ) -> None:
        if isinstance(xs, range):
            progression(origin + step * xs.start, step * xs.step, len(xs), digit)
            return
        lo, hi = (
            (start - origin, stop - origin)
            if step == 1
            else (origin - stop + 1, origin - start + 1)
        )
        for k in range(bisect_left(xs, lo), bisect_left(xs, hi)):
            add(origin + step * xs[k], digit)

    def block(origin: int, width: int, read: Callable[[int], int]) -> None:
        for p in range(max(start, origin), min(stop, origin + width)):
            add(p, read(p - origin))

    # Explicitly reserve the coordinate arithmetic and the clipped integer
    # extraction for a periodic parent. No occurrence-sized zero band lives.
    words = 128 + 8 * (
        (index.bit_length() + start.bit_length() + count.bit_length() + 63) // 64
    )
    if isinstance(source, PeriodicWidthSource):
        words += 4 * ((source.parent.bit_length() + 63) // 64)
    with LedgerReservation(ledger, scratch) as reservation:
        reservation.reserve(nodes=words)
        if isinstance(source, TranslationSource):
            if index < source.entry:
                add(0, (1, 2, 4)[index])
            else:
                pairs, odd = divmod(index - source.entry, 2)
                block(
                    source.padding + pairs,
                    source.width,
                    lambda p: motif_digit(source.motif, p),
                )
                if odd:
                    block(
                        0,
                        source.width,
                        lambda p: 3 * motif_digit(source.motif, source.width - 1 - p),
                    )
        elif isinstance(source, PeriodicWidthSource):
            origin = int(source.seed_extended != bool(index & 1))
            width = (source.parent.bit_length() + 2) // 3
            lo, hi = max(start, origin), min(stop, origin + width)
            if lo < hi:
                value = (source.parent >> (3 * (lo - origin))) & (
                    (1 << (3 * (hi - lo))) - 1
                )
                for p in range(lo, hi):
                    add(p, value & 7)
                    value >>= 3
        elif isinstance(source, ContactSource):
            if not source.covers(index):
                raise ValueError("octal contact leaves its protected frame")
            pairs, odd = divmod(index, 2)
            origin = source.width + pairs - 1
            shift = 2 * pairs
            add(origin, 1)
            positions(source.stations, origin, -1, 1)
            positions(source.movers, origin - shift, -1, 6)
            if odd:
                add(0, 3)
                positions(source.stations, 0, 1, 3)
                positions(source.movers, shift, 1, 2)
                positions(source.movers, shift + 1, 1, 2)
        else:
            # emitted(i) depends on frame[i-1:i+2]. Its support lies in
            # [-1,len(frame)], and the reflected multiplication adds at
            # most one adjacent column. Merge overlapping candidate spans.
            extent = len(source.frame) + 2
            spans = [(max(0, source.width - extent), source.width)]
            if index & 1:
                spans.insert(0, (0, min(source.width, extent)))
            prior = start
            for lo, hi in spans:
                for p in range(max(lo, prior, start), min(hi, stop)):
                    add(p, source.digit_at(index, p))
                prior = max(prior, hi)
        ledger.bump(_SOURCE_HERMITE_CALLS)
        ledger.bump(_SOURCE_HERMITE_TERMS, work)
        return a, b

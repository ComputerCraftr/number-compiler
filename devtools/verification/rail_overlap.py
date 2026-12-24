"""Compute both the driver and window cover from one physical anchor."""

from dataclasses import dataclass

from devtools.verification.rail_joint_invariant import (
    Fixture,
    rail_driver,
    rail_growth,
    rail_prefix_image,
    rail_row,
)
from devtools.verification.rail_scanner import RailScan

_Windows = tuple[frozenset[bytes], ...]


@dataclass(frozen=True, slots=True)
class RailCoverReturn:
    """Results of a bounded executable producer, not a formal certificate."""

    entry: _Windows
    anchor: _Windows
    image: _Windows
    prefix_start: bytes
    prefix_end: bytes
    peak: int
    period: int

    @property
    def anchor_words(self) -> int:
        return sum(map(len, self.anchor))


def advance_rail_windows(
    windows: _Windows, last: int, right: bool, growth: bool, limit: int
) -> _Windows:
    """Join only adjacent words whose common digits agree."""
    image: list[frozenset[bytes]] = []
    if not right:
        image.append(frozenset(rail_row(word, False, last) for word in windows[0]))
    elif growth:
        image.append(
            frozenset(
                rail_row(bytes([last]) + word[:-1], True, word[-1])
                for word in windows[0]
            )
        )
    for previous, following in zip(windows[:-1], windows[1:], strict=True):
        tails: dict[bytes, set[int]] = {}
        for word in following:
            tails.setdefault(word[:-1], set()).add(word[-1])
        joined: set[bytes] = set()
        for word in previous:
            for digit in tails.get(word[1:], ()):
                if right:
                    joined.add(rail_row(word, True, digit))
                else:
                    joined.add(rail_row(word[1:] + bytes([digit]), False, word[0]))
                if len(joined) > limit:
                    raise ValueError("overlap bucket budget exceeded")
        image.append(frozenset(joined))
    if right and not growth:
        image.append(
            frozenset(
                rail_row(word, True, bit) for word in windows[-1] for bit in (0, 5)
            )
        )
    if len(image) != len(windows) or not all(image):
        raise ValueError("empty or incomplete overlap image")
    if any(len(bucket) > limit for bucket in image):
        raise ValueError("overlap bucket budget exceeded")
    return tuple(image)


def compose_rail_cover_return(
    f: Fixture, scan: RailScan, span: int, *, max_bucket: int = 512
) -> RailCoverReturn:
    """Check an inductive cover at the anchor using two applications of the period.

    The first image and the literal entry generate a candidate. The next
    image must lie inside it, including every compatible recombination.
    Only the current windows and the anchor are retained. This executable
    check uses the fixture's physical indexing and width assumptions.
    """
    if type(span) is not int or not 1 <= span <= f.aperture_width:
        raise ValueError("invalid overlap span")
    if type(max_bucket) is not int or max_bucket < 1:
        raise ValueError("invalid overlap budget")
    table, ports, outputs, aperture = rail_driver(f, scan, f.aperture_width)
    anchor: _Windows = tuple(
        frozenset((aperture[i : i + span],)) for i in range(len(aperture) - span + 1)
    )
    entry = anchor
    windows: _Windows = anchor
    peak = 1
    prefix = table[0]
    for lap in range(2):
        for phase, expected in enumerate(outputs):
            slot = phase % len(table)
            heads = {word[0] for word in windows[0]}
            if len(heads) != 1:
                raise ValueError(f"split readout at step {lap * f.period + phase}")
            (digit,) = heads
            if digit != expected or prefix != table[slot]:
                raise ValueError(f"computed physical readout mismatch at phase {phase}")
            if not ports[slot][int(digit >= 5)]:
                raise ValueError(f"driver feedback mismatch at phase {phase}")
            tick = f.tick + phase
            right = (tick % 2 == 0) == (f.rail == "near")
            windows = advance_rail_windows(
                windows, prefix[-1], right, rail_growth(f.seed, tick), max_bucket
            )
            prefix = rail_prefix_image(f, tick, prefix, 5 * int(digit >= 5))
            peak = max(peak, max(map(len, windows)))
        if prefix != table[0]:
            raise ValueError("computed driver does not return to its anchor")
        if lap == 0:
            anchor = tuple(a | b for a, b in zip(anchor, windows, strict=True))
            if any(len(bucket) > max_bucket for bucket in anchor):
                raise ValueError("overlap bucket budget exceeded")
            windows = anchor
    if any(
        not final <= initial for final, initial in zip(windows, anchor, strict=True)
    ):
        raise ValueError("overlap image escapes anchor")
    return RailCoverReturn(entry, anchor, windows, table[0], prefix, peak, f.period)


def check_overlap(
    f: Fixture, scan: RailScan, span: int, *, max_bucket: int = 512
) -> tuple[int, int]:
    """Retain the existing bounded executable overlap-screen interface."""
    result = compose_rail_cover_return(f, scan, span, max_bucket=max_bucket)
    return result.anchor_words, result.peak

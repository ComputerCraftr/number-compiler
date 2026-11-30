"""Bounded ordered prefix-rank actions for authenticated prime sources."""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Iterable, Iterator
from dataclasses import dataclass

ORDERED_WHEEL_210_TERMS: tuple[tuple[int, int], ...] = (
    (1, 1),
    (2, -1),
    (3, -1),
    (5, -1),
    (7, -1),
    (6, 1),
    (10, 1),
    (14, 1),
    (15, 1),
    (21, 1),
    (35, 1),
    (30, -1),
    (42, -1),
    (70, -1),
    (105, -1),
    (210, 1),
)

ORDERED_WHEEL_210_FACTORS = (2, 3, 5, 7)
ORDERED_WHEEL_210_RESIDUES = tuple(
    candidate
    for candidate in range(1, 211)
    if all(candidate % factor for factor in ORDERED_WHEEL_210_FACTORS)
)
_WHEEL_210_RANK = tuple(bisect_right(ORDERED_WHEEL_210_RESIDUES, n) for n in range(210))


def wheel_210_count(value: int) -> int:
    """Count positive integers at most value surviving the 210 wheel."""
    if value < 1:
        return 0
    if value < 210:
        return _WHEEL_210_RANK[value]
    blocks, remainder = divmod(value, 210)
    return blocks * len(ORDERED_WHEEL_210_RESIDUES) + _WHEEL_210_RANK[remainder]


def wheel_210_value(ordinal: int) -> int:
    """Return a one-based wheel value, with zero as the empty boundary."""
    if ordinal < 1:
        return 0
    blocks, index = divmod(ordinal - 1, len(ORDERED_WHEEL_210_RESIDUES))
    return blocks * 210 + ORDERED_WHEEL_210_RESIDUES[index]


# The bounded wheel action is a mathematical constant, not a table indexed by
# occurrences.  Depth five uses two existing 210-wheel ranks, so no packed
# 2310-word tape or larger parent-wheel bitmap is acquired for this projection.
FIXED_WHEEL_PERIODS = (1, 2, 6, 30, 210, 2310)
FIXED_WHEEL_POPULATIONS = (1, 1, 2, 8, 48, 480)
_SMALL_WHEEL_RESIDUES = ((1,), (1,), (1, 5), (1, 7, 11, 13, 17, 19, 23, 29))


def fixed_wheel_rank(limit: int, depth: int) -> int:
    """Exact prefix rank on the fixed consecutive-prime wheel, depth 0..5.

    A caller must authenticate that its own prefix is the indicated wheel.
    Complete periods are multiplied by their population; only one residual
    prefix is projected.  No repeated machine-word tile is constructed.
    """
    if type(depth) is not int or not 0 <= depth < len(FIXED_WHEEL_PERIODS):
        raise ValueError("fixed wheel depth is outside its bounded action")
    if type(limit) is not int:
        raise TypeError("fixed wheel rank limit must be an exact integer")
    if limit <= 0:
        return 0
    if depth == 5:
        return wheel_210_count(limit) - wheel_210_count(limit // 11)
    if depth == 4:
        return wheel_210_count(limit)
    blocks, remainder = divmod(limit, FIXED_WHEEL_PERIODS[depth])
    return blocks * FIXED_WHEEL_POPULATIONS[depth] + bisect_right(
        _SMALL_WHEEL_RESIDUES[depth], remainder
    )


_BOUNDARY_LENGTH = 2310
_BOUNDARY_SURVIVORS = 480
_BOUNDARY_CHUNKS = 37
ORDERED_BOUNDARY_NODE_COST = 125
MAX_SUFFIX_FACTORS = 4


@dataclass(frozen=True, slots=True)
class OrderedRankBoundary2310:
    """Pure fixed boundary data; it does not carry source or phase authority.

    The production DAG admits this conditional action only after validating its
    own consecutive ``(2, 3, 5, 7, 11)`` source prefix. Constructing this value
    directly is useful for arithmetic tests but does not issue that authority.
    """

    chunks: tuple[int, ...]
    cumulative: tuple[int, ...]

    def __post_init__(self) -> None:
        if (
            type(self.chunks) is not tuple
            or len(self.chunks) != _BOUNDARY_CHUNKS
            or type(self.cumulative) is not tuple
            or len(self.cumulative) != _BOUNDARY_CHUNKS + 1
            or type(self.cumulative[0]) is not int
            or self.cumulative[0] != 0
        ):
            raise ValueError("ordered 2310-period boundary has an invalid shape")
        total = 0
        for index, chunk in enumerate(self.chunks):
            if type(chunk) is not int or not 0 <= chunk < 1 << 64:
                raise ValueError("ordered 2310-period boundary has an invalid chunk")
            if type(self.cumulative[index + 1]) is not int:
                raise ValueError("ordered 2310-period boundary has invalid ranks")
            total += chunk.bit_count()
            if self.cumulative[index + 1] != total:
                raise ValueError("ordered 2310-period boundary ranks disagree")
        if self.chunks[-1] >> 6 or total != _BOUNDARY_SURVIVORS:
            raise ValueError("ordered 2310-period boundary has an invalid endpoint")

    @classmethod
    def build(cls) -> OrderedRankBoundary2310:
        """Build the fixed 210-to-2310 boundary without extending parent wheels.

        The caller owns resource reservation and source admission. This helper
        only constructs the small immutable mathematical action.
        """
        residues = ORDERED_WHEEL_210_RESIDUES
        if len(residues) != 48:
            raise RuntimeError("fixed 210-period boundary is malformed")
        chunks = [0] * _BOUNDARY_CHUNKS
        for copy in range(11):
            for residue in residues:
                position = copy * 210 + residue
                if position % 11:
                    index = position - 1
                    chunks[index >> 6] |= 1 << (index & 63)
        cumulative = [0]
        for chunk in chunks:
            cumulative.append(cumulative[-1] + chunk.bit_count())
        if cumulative[-1] != _BOUNDARY_SURVIVORS:
            raise RuntimeError("fixed 2310-period boundary is malformed")
        return cls(tuple(chunks), tuple(cumulative))

    def rank(self, limit: int) -> int:
        """Count positive source positions ``<= limit`` in the boundary."""
        if type(limit) is not int:
            raise TypeError("ordered rank limit must be an exact integer")
        if limit < 1:
            return 0
        full, remainder = divmod(limit, _BOUNDARY_LENGTH)
        block, bits = divmod(remainder, 64)
        prefix = self.cumulative[block]
        if bits:
            prefix += (self.chunks[block] & ((1 << bits) - 1)).bit_count()
        return full * _BOUNDARY_SURVIVORS + prefix


class OrderedRankBoundaryStore:
    """Node-only resource container for one immutable boundary action."""

    __slots__ = ("_boundary",)

    def __init__(self) -> None:
        self._boundary: OrderedRankBoundary2310 | None = None

    def __len__(self) -> int:
        # The boundary is a fixed action payload, not a recurrence state.
        return 0

    def node_count(self) -> int:
        return ORDERED_BOUNDARY_NODE_COST if self._boundary is not None else 0

    def payloads(self) -> Iterator[object]:
        boundary = self._boundary
        if boundary is not None:
            yield boundary

    @property
    def boundary(self) -> OrderedRankBoundary2310 | None:
        return self._boundary

    def publish(self, boundary: OrderedRankBoundary2310) -> None:
        if type(boundary) is not OrderedRankBoundary2310 or self._boundary is not None:
            raise RuntimeError("ordered boundary store is already occupied")
        self._boundary = boundary

    def clear(self) -> bool:
        if self._boundary is None:
            return False
        self._boundary = None
        return True


def ordered_cyclotomic_suffix_rank(
    limit: int,
    boundary: OrderedRankBoundary2310,
    suffix_factors: Iterable[int],
) -> int:
    """Apply exact signed zero-phase pullbacks to the fixed boundary.

    This function is called inside the caller's bounded scratch reservation.
    The suffix is intentionally limited to four factors, so the temporary
    inclusion-exclusion packet contains at most sixteen terms. It is a pure
    arithmetic action: callers must separately authenticate the ordered
    factor source before treating its result as a prime rank.
    """
    if type(limit) is not int or limit < 0:
        raise ValueError("ordered suffix rank limit must be a nonnegative integer")
    if type(boundary) is not OrderedRankBoundary2310:
        raise TypeError("ordered suffix rank requires its boundary owner")
    terms: list[tuple[int, int]] = [(1, 1)]
    suffix_length = 0
    for factor in suffix_factors:
        if type(factor) is not int or factor < 2:
            raise ValueError("ordered suffix factors must be exact integers >= 2")
        suffix_length += 1
        if suffix_length > MAX_SUFFIX_FACTORS:
            raise ValueError("ordered suffix exceeds its bounded packet capacity")
        prior_terms = tuple(terms)
        terms.extend((divisor * factor, -sign) for divisor, sign in prior_terms)
    result = sum(sign * boundary.rank(limit // divisor) for divisor, sign in terms)
    if not 0 <= result <= limit:
        raise RuntimeError("ordered prime rank produced an invalid result")
    return result


__all__ = (
    "FIXED_WHEEL_PERIODS",
    "FIXED_WHEEL_POPULATIONS",
    "MAX_SUFFIX_FACTORS",
    "ORDERED_BOUNDARY_NODE_COST",
    "ORDERED_WHEEL_210_FACTORS",
    "ORDERED_WHEEL_210_RESIDUES",
    "ORDERED_WHEEL_210_TERMS",
    "OrderedRankBoundary2310",
    "OrderedRankBoundaryStore",
    "fixed_wheel_rank",
    "ordered_cyclotomic_suffix_rank",
)

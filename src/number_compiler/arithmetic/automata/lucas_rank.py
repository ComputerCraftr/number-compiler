"""Arithmetic inlet rank for a fixed/free Boolean face, without visiting it.

Adapted from the Pow5 GF(2) Lucas carry prefix contraction. Rank is a
transient receiving query, never an identifier or an occurrence certificate.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field


def first_masked_coordinate(free: int, fixed: int, start: int) -> int | None:
    """Least coordinate in an admitted face at or above start, without a rank."""
    if (
        any(type(v) is not int or v < 0 for v in (free, fixed, start))
        or free & fixed
        or max(free.bit_length(), fixed.bit_length()) > 4096
    ):
        raise ValueError("invalid masked Lucas coordinate")
    target = max(0, start - fixed)
    if target > free:
        return None
    excluded = target & ~free
    if not excluded:
        return fixed + target
    # At the most significant incompatible bit, a greater submask must
    # raise a higher permitted zero. Raise the lowest such bit and clear
    # every lower bit. No survival count or enumeration is needed.
    available = free & ~target & ~((1 << excluded.bit_length()) - 1)
    if not available:
        return None
    bit = available & -available
    return fixed + ((target & ~(bit - 1)) | bit)


@dataclass(frozen=True, slots=True)
class MaskedFace:
    """Coordinates fixed | submask(free), in increasing numerical order."""

    free: int
    fixed: int = 0
    _runs: tuple[tuple[int, int], ...] = field(init=False, repr=False)

    def __post_init__(self) -> None:
        if (
            type(self.free) is not int
            or type(self.fixed) is not int
            or min(self.free, self.fixed) < 0
            or self.free & self.fixed
            or max(self.free.bit_length(), self.fixed.bit_length()) > 4096
        ):
            raise ValueError("invalid masked Lucas inlet")
        remaining = self.free
        runs: list[tuple[int, int]] = []
        while remaining:
            start = (remaining & -remaining).bit_length() - 1
            tail = remaining >> start
            length = (tail ^ (tail + 1)).bit_length() - 1
            runs.append((start, length))
            remaining ^= ((1 << length) - 1) << start
        object.__setattr__(self, "_runs", tuple(runs))

    def rank(self, stop: int) -> int:
        """Number of admitted coordinates strictly below stop."""
        if type(stop) is not int:
            raise TypeError("masked inlet bound must be integral")
        target = stop - self.fixed - 1
        if target < 0:
            return 0
        if target >= self.free:
            return 1 << self.free.bit_count()
        # At the highest forbidden one, all lower selected bits can be set.
        # The resulting word is the greatest admitted submask <= target.
        excluded = target & ~self.free
        if excluded:
            target |= (1 << (excluded.bit_length() - 1)) - 1
        ordinal = offset = 0
        for start, length in self._runs:
            ordinal |= ((target >> start) & ((1 << length) - 1)) << offset
            offset += length
        return ordinal + 1

    @property
    def rank_words(self) -> int:
        """Conservative word-work bound for one rank query."""
        return (1 + len(self._runs)) * (1 + (self.free | self.fixed).bit_length() // 64)

    def low_residue_masses(self, stop: int, period: int) -> tuple[int, ...]:
        """Exact clipped masses for power-of-two phases (no phase-word sweep)."""
        if type(period) is not int or period < 1 or period & (period - 1):
            raise ValueError("low residue period must be a power of two")
        low = period - 1
        upper = MaskedFace(self.free & ~low, self.fixed & ~low)
        return tuple(
            upper.rank(stop - residue)
            if residue & (low & ~self.free) == self.fixed & low
            else 0
            for residue in range(period)
        )


def iter_lucas_fermat_indices(
    face: MaskedFace, *, offset: int, max_indices: int
) -> Iterator[int]:
    """Iterate source-selected Fermat labels in order, without a Lucas row.

    The caller supplies the independent unshifted face and the Rule60/90
    spacing offset. The finite label count is admitted before iteration.
    """
    if type(face) is not MaskedFace or face.fixed:
        raise ValueError("Lucas source requires an unshifted masked face")
    if type(offset) is not int or offset not in (0, 1):
        raise ValueError("Lucas spacing offset must be 0 or 1")
    if type(max_indices) is not int or max_indices < 0:
        raise ValueError("Lucas label budget must be a nonnegative exact integer")
    if face.free.bit_count() > max_indices:
        raise ValueError("Lucas label budget exceeded")

    def labels() -> Iterator[int]:
        remaining = face.free
        while remaining:
            bit = remaining & -remaining
            yield bit.bit_length() - 1 + offset
            remaining ^= bit

    return labels()


def rule90_source_point(face: MaskedFace, bit: int) -> int:
    """Read one bit of the unshifted binary Lucas source without a row."""
    if type(face) is not MaskedFace or face.fixed:
        raise ValueError("Rule 90 source requires an unshifted masked face")
    if type(bit) is not int or bit < 0:
        raise ValueError("Rule 90 bit must be a nonnegative integer")
    return int(bit % 2 == 0 and (bit // 2) & ~face.free == 0)


def rule90_source_onset(face: MaskedFace, start: int) -> int | None:
    """Return the first admitted source bit at or after a coordinate."""
    if type(face) is not MaskedFace or face.fixed:
        raise ValueError("Rule 90 source requires an unshifted masked face")
    if type(start) is not int or start < 0:
        raise ValueError("Rule 90 start must be a nonnegative integer")
    coordinate = first_masked_coordinate(face.free, 0, (start + 1) // 2)
    return None if coordinate is None else 2 * coordinate


def rule90_source_window(
    face: MaskedFace, start: int, count: int, *, max_bits: int
) -> bytes:
    """Read an explicitly bounded source interval without an expanded row."""
    if type(face) is not MaskedFace or face.fixed:
        raise ValueError("Rule 90 source requires an unshifted masked face")
    if any(type(value) is not int or value < 0 for value in (start, count, max_bits)):
        raise ValueError("invalid Rule 90 window")
    if count > max_bits:
        raise ValueError("Rule 90 window budget exceeded")
    if not count:
        return b""
    onset = rule90_source_onset(face, start)
    if onset is None or onset >= start + count:
        return bytes(count)
    return bytes(rule90_source_point(face, start + offset) for offset in range(count))

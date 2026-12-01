"""Bounded ×5 word-RAM terminal actions composed as spatial macro cells.

The caller owns the source cursor and the reservation for the candidate tree.
A key is a complete local inlet (including its lower causal halo), not an
exponent or occurrence. The finite span is the response geometry. Internal
nodes carry per-row ordered responses and a terminal endpoint; only bounded
leaves retain digit lanes for explicit subinterval demands.
"""

from __future__ import annotations

import os
from collections.abc import Callable, Mapping
from typing import NamedTuple, cast

from number_compiler.arithmetic.automata import carry_spacetime_trace as packed
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    MatrixEntries,
    multiply_entries,
)
from number_compiler.kernels import native_continuant_module

BandKey = tuple[int, int, int, int]
_NativeRows = tuple[tuple[bytes, MatrixEntries], ...]
_IDENTITY = (1, 0, 0, 1)
_ZERO_DIGIT = (1, 1, 1, 0)


def _fold(digits: bytes) -> MatrixEntries:
    a, b, c, d = _IDENTITY
    for digit in digits:
        x = digit + 1
        a, b, c, d = a * x + b, a, c * x + d, c
    return a, b, c, d


def _zero_prefixes() -> tuple[MatrixEntries, ...]:
    values: list[MatrixEntries] = [_IDENTITY]
    for _ in range(68):
        values.append(multiply_entries(values[-1], _ZERO_DIGIT))
    return tuple(values)


_ZERO_PREFIXES = _zero_prefixes()
_ZERO_INVERSES = tuple(
    (d, -b, -c, a) if index % 2 == 0 else (-d, b, c, -a)
    for index, (a, b, c, d) in enumerate(_ZERO_PREFIXES)
)


class _RowAction(NamedTuple):
    significant: int
    padded: MatrixEntries
    trimmed: MatrixEntries


class SpatialBand(NamedTuple):
    key: BandKey
    rows: tuple[_RowAction, ...]
    endpoint: int
    children: tuple[SpatialBand, SpatialBand] | None = None  # lower, higher
    leaf_rows: tuple[int, ...] = ()

    @property
    def width(self) -> int:
        return self.key[1]

    def segment(self, row: int, start: int, length: int) -> MatrixEntries:
        """MSD-first clip in the padded spatial band, no sibling decoding."""
        if length == 0:
            return _IDENTITY
        action = self.rows[row]
        if start == 0 and length == self.width:
            return action.padded
        if start == self.width - action.significant and length == action.significant:
            return action.trimmed
        if self.children is None:
            shift = 24 * (self.width - start - length)
            value = (self.leaf_rows[row] >> shift) & ((1 << (24 * length)) - 1)
            return _fold(value.to_bytes(3 * length, "big")[2::3])
        low, high = self.children
        end = start + length
        if end <= high.width:
            return high.segment(row, start, length)
        if start >= high.width:
            return low.segment(row, start - high.width, length)
        return multiply_entries(
            high.segment(row, start, high.width - start),
            low.segment(row, 0, end - high.width),
        )


class OrderedSpatialBand(NamedTuple):
    """One completed macro action with chronological ordered response."""

    root: SpatialBand
    widths: tuple[int, ...]
    entries: MatrixEntries
    cache: tuple[tuple[BandKey, SpatialBand], ...]

    @property
    def product(self) -> Matrix2:
        return Matrix2(self.entries)

    @property
    def endpoint(self) -> int:
        return self.root.endpoint

    @property
    def length(self) -> int:
        return sum(self.widths)

    def segment(self, start: int, length: int) -> Matrix2:
        if not 0 <= start <= self.length or not 0 <= length <= self.length - start:
            raise ValueError("spatial ordered clip exceeds admitted block")
        if start == 0 and length == self.length:
            return self.product
        product = _IDENTITY
        for row, width in enumerate(self.widths):
            if not length:
                break
            if start >= width:
                start -= width
                continue
            size = min(length, width - start)
            product = multiply_entries(
                product, self.root.segment(row, self.root.width - width + start, size)
            )
            length -= size
            start = 0
        return Matrix2(product)


def _split(length: int) -> int:
    return length // 2 if length > 16 else 0


def _band_key(source24: int, start: int, length: int, span: int) -> BandKey:
    """Include exactly the lower causal halo of this spatial cut."""
    below = min(start, span)
    inlet = (source24 >> (24 * (start - below))) & ((1 << (24 * (length + below))) - 1)
    return inlet, length, below, span


def _action_key(key: BandKey) -> BandKey:
    """Replace the lower halo by its complete sequence of incoming carries.

    At tick t the incoming carry is floor(C / 5**(span-t)), where
    C=floor(5**span * lower / 10**below). Thus the final carry C
    determines every earlier carry, without admitting a source epoch.
    """
    inlet, width, below, span = key
    lower = sum(((inlet >> (24 * i)) & 15) * 10**i for i in range(below))
    carry = (5**span * lower) // (10**below)
    return inlet >> (24 * below), width, carry, span


def _candidate_words(width: int, span: int) -> int:
    """Conservative 64-bit units for one tree, its maps and build scratch."""
    total = width + span
    pending = [(0, total)]
    words = 512
    while pending:
        lo, length = pending.pop()
        # Per-node key, references, bounded endpoints, two 2x2 responses
        # per row, packed leaf lanes and Python integer/container overhead.
        words += 64 + span * (96 + 2 * length)
        mid = _split(length)
        if mid:
            pending.extend(((lo, mid), (lo + mid, length - mid)))
    return words


_CANDIDATE_WORDS = tuple(
    tuple(_candidate_words(w, h) for h in range(1, 5)) for w in range(1, 33)
)


def candidate_words(width: int, span: int) -> int:
    if width <= 32:
        return _CANDIDATE_WORDS[width - 1][span - 1]
    return _candidate_words(width, span)


def _leaf(key: BandKey, values: tuple[int, ...] | None = None) -> SpatialBand:
    inlet, width, below, span = key
    native_rows: _NativeRows | None = None
    if values is None and os.environ.get("NUMBER_COMPILER_ENABLE_CF_CONTINUANT") == "1":
        native = getattr(native_continuant_module(), "spatial_ordered_tile", None)
        if callable(native):
            native_rows = cast(Callable[[bytes, int, int, int], _NativeRows], native)(
                inlet.to_bytes(3 * (width + below), "little")[::3],
                width,
                below,
                span,
            )
            values = tuple(int.from_bytes(row[0], "little") for row in native_rows)
    if values is None:
        values = packed._trace_leaf(inlet, width, below, span)
    actions: list[_RowAction] = []
    for index, value in enumerate(values):
        significant = (value.bit_length() + 23) // 24
        if native_rows is not None:
            padded = native_rows[index][1]
            trimmed = multiply_entries(_ZERO_INVERSES[width - significant], padded)
        else:
            digits = value.to_bytes(3 * width, "big")[2::3]
            trimmed = _fold(digits[width - significant :])
            padded = (
                trimmed
                if significant == width
                else multiply_entries(_ZERO_PREFIXES[width - significant], trimmed)
            )
        actions.append(_RowAction(significant, padded, trimmed))
    return SpatialBand(key, tuple(actions), values[-1], leaf_rows=values)


def _join(key: BandKey, low: SpatialBand, high: SpatialBand) -> SpatialBand:
    rows: list[_RowAction] = []
    for lower, higher in zip(low.rows, high.rows, strict=True):
        padded = multiply_entries(higher.padded, lower.padded)
        if higher.significant:
            significant = low.width + higher.significant
            trimmed = (
                padded
                if significant == key[1]
                else multiply_entries(higher.trimmed, lower.padded)
            )
        else:
            significant, trimmed = lower.significant, lower.trimmed
        rows.append(_RowAction(significant, padded, trimmed))
    endpoint = (high.endpoint << (24 * low.width)) | low.endpoint
    return SpatialBand(key, tuple(rows), endpoint, (low, high))


def compile_ordered_spatial_band(
    source24: int,
    width: int,
    span: int,
    previous: OrderedSpatialBand | None,
    raw: dict[BandKey, tuple[int, ...]] | None = None,
) -> OrderedSpatialBand:
    """Probe complete band actions before splitting or invoking a leaf.

    The cache is query-owned and bounded by the preceding tree. A hit
    needs neither a packed convolution nor a refold of the output digits.
    """
    if type(width) is not int or not 1 <= width <= 64:
        raise ValueError("ordered spatial source width outside bounded kernel")
    if type(span) is not int or not 1 <= span <= 4:
        raise ValueError("ordered spatial span outside bounded kernel")
    if type(source24) is not int or not 0 <= source24 < 1 << (24 * width):
        raise ValueError("ordered spatial source outside its declared width")
    ones = ((1 << (24 * width)) - 1) // ((1 << 24) - 1)
    if source24 & ~(15 * ones) or (source24 + 6 * ones) & (16 * ones):
        raise ValueError("invalid decimal lane in ordered spatial source")
    if width > 1 and not source24 >> (24 * (width - 1)):
        raise ValueError("ordered spatial source width is not significant")
    total = width + span
    root_key = (source24, total, 0, span)
    if previous is not None and previous.root.key == root_key:
        return previous
    old = {} if previous is None else dict(previous.cache)
    new: dict[BandKey, SpatialBand] = {}

    # Postorder preserves the original low-before-high construction order.
    # Probe every node before descending so repeated keys and prior whole
    # actions do not repeat leaf work.
    pending = [(0, total, False)]
    values: list[SpatialBand] = []
    found: SpatialBand | None
    while pending:
        lo, length, joining = pending.pop()
        key = _band_key(source24, lo, length, span)
        action = _action_key(key)
        if joining:
            high = values.pop()
            low = values.pop()
            found = _join(key, low, high)
        else:
            found = new.get(action) or old.get(action)
            if found is None:
                # Promote an issued raw tile without dispatching its terminal.
                lanes = None if raw is None else raw.get(key)
                if lanes is not None:
                    found = _leaf(key, lanes)
                else:
                    mid = _split(length)
                    if mid:
                        pending.extend(
                            (
                                (lo, length, True),
                                (lo + mid, length - mid, False),
                                (lo, mid, False),
                            )
                        )
                        continue
                    found = _leaf(key)
        new[action] = found
        values.append(found)

    assert len(values) == 1
    root = values[0]
    widths = tuple(max(1, row.significant) for row in root.rows)
    product = _IDENTITY
    for row in root.rows:
        product = multiply_entries(
            product, row.trimmed if row.significant else _ZERO_DIGIT
        )
    return OrderedSpatialBand(root, widths, product, tuple(new.items()))


def has_reusable_band(
    source24: int,
    width: int,
    span: int,
    previous: OrderedSpatialBand | None,
    raw: Mapping[BandKey, tuple[int, ...]],
) -> bool:
    """Probe complete local tile keys; no physical leaf or matrix fold."""
    total = width + span
    root = (source24, total, 0, span)
    if (previous is not None and previous.root.key == root) or root in raw:
        return True
    if total <= 16 or not raw and previous is None:
        return False
    old = {} if previous is None else dict(previous.cache)
    pending = [(0, total)]
    while pending:
        lo, length = pending.pop()
        key = _band_key(source24, lo, length, span)
        if _action_key(key) in old or (length > 16 and key in raw):
            return True
        mid = _split(length)
        if mid:
            pending.extend(((lo, mid), (lo + mid, length - mid)))
    return False

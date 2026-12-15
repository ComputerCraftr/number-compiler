"""Exact packed support contraction for uniquely extended source relations."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .lucas_tensor import BooleanFactor, TensorWork


@dataclass(frozen=True, slots=True)
class _Producer:
    inputs: tuple[int, ...]
    outputs: tuple[int, ...]
    live: tuple[int, ...]


def contract_unique_extension(
    factors: tuple[BooleanFactor, ...], axes: tuple[int, ...], work: TensorWork
) -> int | None:
    """Prove an acyclic producer orientation, then count exact extensions.

    None means this orientation is not useful; retain ordinary separator
    contraction. Axis order is only an orientation candidate. Every local
    dependency is checked, and remaining guards are not dropped.
    """
    if len(axes) < 32 or not any(len(f.scope) >= 5 for f in factors):
        return None
    produced: set[int] = set()
    producers: list[_Producer] = []
    guards: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for factor in factors:
        scope = factor.scope
        width = len(scope)
        live = factor.support_points(work)
        if not live:
            return 0
        if len(live) == len(factor.values):
            continue
        # At least ceil(log2(support size)) input bits are necessary.
        start = (len(live) - 1).bit_length()
        for split in range(start, width):
            inputs, outputs = scope[:split], scope[split:]
            work.charge(1 + width)
            if produced.intersection(outputs) or (
                inputs and max(inputs) >= min(outputs)
            ):
                continue
            mask = (1 << split) - 1
            work.charge(len(live))
            if len({point & mask for point in live}) != len(live):
                continue
            producers.append(_Producer(inputs, outputs, live))
            produced.update(outputs)
            break
        else:
            guards.append((scope, live))
    free = tuple(axis for axis in axes if axis not in produced)
    width = len(free)
    if not producers or width > work.max_width:
        return None
    producers.sort(key=lambda row: min(row.outputs))
    work.charge(len(producers) * (1 + len(producers).bit_length()))
    cells = 1 << width
    limbs = max(1, (cells + 63) // 64)
    # Charge independent axes and word operations, not deterministic outputs
    # as if they were additional free assignments.
    work.table(width, (width + 1) * limbs)
    full = (1 << cells) - 1
    planes = {
        axis: full ^ (full // ((1 << (1 << i)) + 1)) for i, axis in enumerate(free)
    }
    valid = full
    uses: dict[int, int] = {}
    for scope in [row.inputs for row in producers] + [scope for scope, _ in guards]:
        work.charge(1 + len(scope))
        for axis in scope:
            uses[axis] = uses.get(axis, 0) + 1
    for axis in free:
        if axis not in uses:
            del planes[axis]

    def release(scope: tuple[int, ...]) -> None:
        work.charge(len(scope))
        for axis in scope:
            uses[axis] -= 1
            if not uses[axis]:
                del planes[axis]

    def selected(scope: tuple[int, ...], point: int) -> int:
        work.charge(limbs * (1 + 2 * len(scope)))
        term = full
        for i, axis in enumerate(scope):
            plane = planes[axis]
            term &= plane if point >> i & 1 else full ^ plane
        return term

    for row in producers:
        # Strictly increasing producer labels establish topological order.
        values = [0] * len(row.outputs)
        admitted = 0
        # Reuse common prefixes of the local input truth table. This is a
        # small directed Boolean trie, not a tree of represented source
        # assignments. Each edge performs one packed AND over the same
        # independent inlet; complements are computed once per axis.
        prefixes = {0: full}
        for i, axis in enumerate(row.inputs):
            mask = (1 << (i + 1)) - 1
            keys = {point & mask for point in row.live}
            work.charge(len(row.live) + len(keys) + limbs)
            high = planes[axis]
            low = full ^ high
            bit = 1 << i
            next_prefixes = {}
            for prefix in keys:
                work.charge(limbs)
                next_prefixes[prefix] = prefixes[prefix & (bit - 1)] & (
                    high if prefix & bit else low
                )
            prefixes = next_prefixes
        inlet_mask = (1 << len(row.inputs)) - 1
        for point in row.live:
            term = prefixes[point & inlet_mask]
            admitted |= term
            output = point >> len(row.inputs)
            work.charge(limbs * (1 + output.bit_count()))
            while output:
                bit = output & -output
                values[bit.bit_length() - 1] |= term
                output ^= bit
        valid &= admitted
        if not valid:
            return 0
        work.charge(limbs * (1 + len(values)))
        release(row.inputs)
        planes.update(
            (axis, value)
            for axis, value in zip(row.outputs, values, strict=True)
            if uses.get(axis, 0)
        )
    for scope, live in guards:
        admitted = 0
        for point in live:
            admitted |= selected(scope, point)
            work.charge(limbs)
        valid &= admitted
        release(scope)
        if not valid:
            return 0
    work.charge(limbs)
    return valid.bit_count()

"""Exact affine support reduction on the independent Boolean source axes."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .lucas_tensor import BooleanFactor, TensorWork


def contract_affine_support(
    factors: tuple[BooleanFactor, ...], axes: tuple[int, ...], work: TensorWork
) -> int | None:
    """Return the exact affine count, or None on a genuinely nonlinear factor.

    A local support is affine precisely when its translated span has the
    same cardinality. Row reduction proves that condition, including for
    contradictory and fixed constraints. No free-face truth table is built.
    """
    if not any(len(f.scope) >= 3 for f in factors):
        return None
    indices = {axis: i for i, axis in enumerate(axes)}
    work.charge(len(axes))
    n = len(axes)
    rhs = 1 << n
    limbs = max(1, (n + 64) // 64)
    rows: dict[int, int] = {}
    for factor in factors:
        points = factor.support_points(work)
        if not points:
            return 0
        if len(points) & (len(points) - 1):
            return None
        if len(points) == len(factor.values):
            continue
        origin = points[0]
        basis: dict[int, int] = {}
        for point in points[1:]:
            v = point ^ origin
            while v:
                p = v.bit_length() - 1
                work.charge(1)
                if p not in basis:
                    basis[p] = v
                    break
                v ^= basis[p]
        if 1 << len(basis) != len(points):
            return None
        # Reduce pivot columns, obtaining the exact local parity equations.
        for p in sorted(basis):
            for q in basis:
                work.charge(1)
                if q > p and (basis[q] >> p) & 1:
                    basis[q] ^= basis[p]
        for j in range(len(factor.scope)):
            if j in basis:
                continue
            work.charge(1 + len(basis) + len(factor.scope) * limbs)
            local = (1 << j) | sum(1 << p for p, v in basis.items() if v >> j & 1)
            row = sum(
                1 << indices[a] for i, a in enumerate(factor.scope) if local >> i & 1
            )
            if (origin & local).bit_count() & 1:
                row |= rhs
            while row & (rhs - 1):
                p = (row & (rhs - 1)).bit_length() - 1
                work.charge(limbs)
                if p not in rows:
                    rows[p] = row
                    break
                row ^= rows[p]
            else:
                if row:
                    return 0
    work.charge(limbs)
    return 1 << (n - len(rows))

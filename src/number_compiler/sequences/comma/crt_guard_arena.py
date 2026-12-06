"""Bounded exact CRT guard arena for one source-owned clock construction."""

from __future__ import annotations

from collections.abc import Callable
from math import gcd

from number_compiler.resources.ledger import LedgerReservation
from number_compiler.sequences.comma.weighted_index_locator import PERIOD

Charge = Callable[[int], None]

RadixNode = tuple[int, tuple[int, ...]]
AXES = (11, 7, 4, 3)


class CRTClockScratch:
    """Reserve capacity before interning logical temporary objects."""

    def __init__(self, reservation: LedgerReservation) -> None:
        self.reservation = reservation
        self.used = 0
        self.capacity = 0

    def hold(self, amount: int = 1) -> None:
        needed = self.used + amount
        if needed > self.capacity:
            extra = ((needed - self.capacity + 127) // 128) * 128
            self.reservation.reserve(nodes=extra)
            self.capacity += extra
        self.used = needed

    def drop(self, amount: int) -> None:
        if not 0 <= amount <= self.used:
            raise ArithmeticError("CRT temporary allocation accounting changed")
        self.used -= amount

    def trim(self) -> None:
        """Release capacity only after its associated scratch objects are dead."""
        spare = self.capacity - self.used
        if spare:
            self.reservation.release(nodes=spare)
            self.capacity = self.used


class CRTGuardArena:
    """Reduced ordered CRT decision diagrams; no raw 924-bit support word."""

    def __init__(self, work: Charge, hold: Charge, drop: Charge) -> None:
        self.work, self.hold, self.drop = work, hold, drop
        self.nodes: list[RadixNode | None] = [None, None]
        self.keys: dict[RadixNode, int] = {}
        self.binary: dict[tuple[bool, int, int], int] = {}
        self.parts: dict[tuple[int, int, int], tuple[int, ...]] = {}
        self.shifts: dict[int, int] = {}
        self.scopes: dict[tuple[int, int], int] = {}
        self.operations = 0
        hold(12)

    def node(self, axis: int, children: tuple[int, ...]) -> int:
        if children.count(children[0]) == len(children):
            return children[0]
        key = (axis, children)
        found = self.keys.get(key)
        if found is not None:
            return found
        self.hold(3)  # node, child tuple, interning entry
        result = len(self.nodes)
        self.nodes.append(key)
        self.keys[key] = result
        return result

    def get(self, u: int) -> RadixNode:
        n = self.nodes[u]
        if n is None:
            raise ArithmeticError("CRT terminal has no branch")
        return n

    def scope(self, period: int, residue: int) -> int:
        if period <= 0 or PERIOD % period:
            raise ValueError("unsupported CRT selector period")
        key = (period, residue % period)
        found = self.scopes.get(key)
        if found is not None:
            return found
        result = 1
        for axis in range(len(AXES) - 1, -1, -1):
            q = gcd(period, AXES[axis])
            if q > 1:
                result = self.node(
                    axis,
                    tuple(
                        result if j % q == key[1] % q else 0 for j in range(AXES[axis])
                    ),
                )
        self.hold(2)
        self.scopes[key] = result
        return result

    def combine(self, union: bool, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        if u == v:
            return u
        if u == 0:
            return v if union else 0
        if u == 1:
            return 1 if union else v
        key = (union, u, v)
        found = self.binary.get(key)
        if found is not None:
            return found
        self.work(1)
        self.operations += 1
        a, us = self.get(u)
        b, vs = self.get(v)
        axis = min(a, b)
        left = us if a == axis else (u,) * AXES[axis]
        right = vs if b == axis else (v,) * AXES[axis]
        result = self.node(
            axis,
            tuple(self.combine(union, x, y) for x, y in zip(left, right, strict=True)),
        )
        # A bounded *local algebra* memo, not an occurrence-history cache.
        if len(self.binary) >= 4096:
            self.drop(2 * len(self.binary))
            self.binary.clear()
        self.hold(2)
        self.binary[key] = result
        return result

    def partition(self, u: int, period: int, axis: int = 0) -> tuple[int, ...]:
        """Pull back the small-period selector in one factored operation."""
        if period == 1:
            return (u,)
        if u == 0:
            return (0,) * period
        if u == 1:
            return tuple(self.scope(period, r) for r in range(period))
        if self.get(u)[0] > axis and gcd(period, AXES[axis]) == 1:
            return self.partition(u, period, axis + 1)
        key = (u, period, axis)
        found = self.parts.get(key)
        if found is not None:
            return found
        self.work(1)
        self.operations += 1
        radix = AXES[axis]
        q = gcd(period, radix)
        tail = period // q
        children = self.get(u)[1] if u > 1 and self.get(u)[0] == axis else (u,) * radix
        parts = tuple(self.partition(v, tail, axis + 1) for v in children)
        result = tuple(
            self.node(
                axis,
                tuple(
                    parts[j][r % tail] if j % q == r % q else 0 for j in range(radix)
                ),
            )
            for r in range(period)
        )
        if len(self.parts) >= 4096:
            self.drop(3 * len(self.parts))
            self.parts.clear()
        self.hold(3)
        self.parts[key] = result
        return result

    def shift(self, u: int) -> int:
        """The simultaneous CRT translation r -> r+1, not an occurrence index."""
        if u <= 1:
            return u
        found = self.shifts.get(u)
        if found is not None:
            return found
        self.work(1)
        axis, children = self.get(u)
        result = self.node(
            axis,
            tuple(
                self.shift(children[(j - 1) % AXES[axis]]) for j in range(AXES[axis])
            ),
        )
        self.hold(1)
        self.shifts[u] = result
        return result

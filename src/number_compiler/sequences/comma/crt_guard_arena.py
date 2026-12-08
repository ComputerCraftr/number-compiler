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

    def union(self, u: int, v: int, *, overlap_error: str | None = None) -> int:
        """Form an exact union and optionally check disjointness in the same pass."""
        checked = overlap_error is not None
        tasks: list[tuple[bool, int, int, int]] = [(False, u, v, 0)]
        values: list[int] = []
        while tasks:
            finish, u, v, axis = tasks.pop()
            if u > v:
                u, v = v, u
            key = (checked, u, v)
            if finish:
                size = AXES[axis]
                children = tuple(values[-size:])
                del values[-size:]
                result = self.node(axis, children)
                if len(self.binary) >= 4096:
                    self.drop(2 * len(self.binary))
                    self.binary.clear()
                self.hold(2)
                self.binary[key] = result
                values.append(result)
                continue
            if u == 0:
                values.append(v)
            elif u == v or u == 1:
                if overlap_error is not None:
                    raise PermissionError(overlap_error)
                values.append(u)
            elif key in self.binary:
                values.append(self.binary[key])
            else:
                self.work(1)
                self.operations += 1
                a, us = self.get(u)
                b, vs = self.get(v)
                axis = min(a, b)
                left = us if a == axis else (u,) * AXES[axis]
                right = vs if b == axis else (v,) * AXES[axis]
                tasks.append((True, u, v, axis))
                for x, y in reversed(tuple(zip(left, right, strict=True))):
                    tasks.append((False, x, y, 0))
        if len(values) != 1:
            raise ArithmeticError("CRT combine traversal did not close")
        return values[0]

    def partition(self, u: int, period: int, axis: int = 0) -> tuple[int, ...]:
        """Pull back the small-period selector in one factored operation."""
        tasks: list[tuple[bool, int, int, int]] = [(False, u, period, axis)]
        values: list[tuple[int, ...]] = []
        while tasks:
            finish, u, period, axis = tasks.pop()
            key = (u, period, axis)
            if finish:
                radix = AXES[axis]
                q = gcd(period, radix)
                tail = period // q
                parts = values[-radix:]
                del values[-radix:]
                result = tuple(
                    self.node(
                        axis,
                        tuple(
                            parts[j][r % tail] if j % q == r % q else 0
                            for j in range(radix)
                        ),
                    )
                    for r in range(period)
                )
                if len(self.parts) >= 4096:
                    self.drop(3 * len(self.parts))
                    self.parts.clear()
                self.hold(3)
                self.parts[key] = result
                values.append(result)
            elif period == 1:
                values.append((u,))
            elif u == 0:
                values.append((0,) * period)
            elif u == 1:
                values.append(tuple(self.scope(period, r) for r in range(period)))
            elif self.get(u)[0] > axis and gcd(period, AXES[axis]) == 1:
                tasks.append((False, u, period, axis + 1))
            elif key in self.parts:
                values.append(self.parts[key])
            else:
                self.work(1)
                self.operations += 1
                radix = AXES[axis]
                q = gcd(period, radix)
                tail = period // q
                children = self.get(u)[1] if self.get(u)[0] == axis else (u,) * radix
                tasks.append((True, u, period, axis))
                for child in reversed(children):
                    tasks.append((False, child, tail, axis + 1))
        if len(values) != 1:
            raise ArithmeticError("CRT partition traversal did not close")
        return values[0]

    def shift(self, u: int) -> int:
        """The simultaneous CRT translation r -> r+1, not an occurrence index."""
        tasks: list[tuple[bool, int]] = [(False, u)]
        values: list[int] = []
        while tasks:
            finish, node = tasks.pop()
            if node <= 1:
                values.append(node)
            elif finish:
                axis, _ = self.get(node)
                size = AXES[axis]
                children = tuple(values[-size:])
                del values[-size:]
                result = self.node(axis, children)
                self.hold(1)
                self.shifts[node] = result
                values.append(result)
            elif node in self.shifts:
                values.append(self.shifts[node])
            else:
                self.work(1)
                axis, children = self.get(node)
                tasks.append((True, node))
                for j in range(AXES[axis] - 1, -1, -1):
                    tasks.append((False, children[(j - 1) % AXES[axis]]))
        if len(values) != 1:
            raise ArithmeticError("CRT shift traversal did not close")
        return values[0]

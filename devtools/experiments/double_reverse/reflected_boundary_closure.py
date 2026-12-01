"""Bounded offline closure for demanded 2rev10 decimal boundary observations.

The supplied roots must come from the same two consecutive source occurrences.
The closure checks every exterior decimal digit. It proves a finite transition
property of those supplied words, without authenticating their provenance or
issuing a production cache entry.
"""

from __future__ import annotations

from collections import deque
from contextlib import closing
from dataclasses import dataclass
from itertools import islice
from math import lcm
from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.radix import value_from_lsd_digits
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


@dataclass(frozen=True, slots=True)
class IssuedBoundaryRoots:
    width: int
    phase: int
    current_low: bytes
    following_low: bytes


def issued_boundary_roots(term: DoubleReverseTerm, context: int) -> IssuedBoundaryRoots:
    """Read both parity roots from a single existing, certified physical row."""
    if type(context) is not int or context < 2:
        raise ValueError("reflected context must contain at least two digits")
    root = term.issued_completed_endpoint_root()
    if root is None:
        raise ValueError("reflected roots require an already issued endpoint")
    engine = term._adapter.temporal_hashlife
    width = engine.arena.nodes[root].length
    if context >= width:
        raise ValueError("reflected context needs one exterior source digit")
    phase = engine.certify(root)
    if phase is None:
        raise ValueError("reflected roots require the exact C0 phase")
    with closing(term._iter_symbols(root, reverse=True)) as digits:
        current = bytes(islice(digits, context))
    carry = 0
    following = bytearray()
    with closing(term._iter_symbols(root, reverse=False)) as digits:
        for digit in islice(digits, context):
            # The original high edge is read in reverse's receiving order.
            # Doubling starts at the new units edge with carry zero.
            carry, output = divmod(2 * digit + carry, 10)
            following.append(output)
    if len(current) != context or len(following) != context:
        raise ArithmeticError("issued reflected context lost its alignment")
    return IssuedBoundaryRoots(width, phase, current, bytes(following))


@dataclass(frozen=True, slots=True)
class ReflectedBoundaryClosure:
    width: int
    period: int
    context: int
    states: frozenset[tuple[int, bytes]]
    suffixes: tuple[bytes, ...]
    physical_growth: tuple[int, ...]
    checked_edges: int

    def ends(self, phase: int) -> tuple[str, str]:
        phase %= self.period
        here = self.suffixes[phase]
        following = self.suffixes[(phase + 1) % self.period]
        next_value = value_from_lsd_digits(following, 10)
        if next_value % 2:
            raise ValueError("next source projection does not divide by two")
        prefix_value = next_value // 2 % 10**self.width
        prefix = f"{prefix_value:0{self.width}d}"[::-1]
        suffix = "".join(str(digit) for digit in reversed(here[: self.width]))
        return prefix, suffix


def candidate_reflected_period(
    first: bytes, second: bytes, *, max_states: int, max_period: int
) -> int:
    """Find a candidate from two fixed-exterior lassos, bounded in size.

    The candidate describes these lassos. Use the full ten-way closure to
    decide whether it also describes every exterior continuation.
    """
    if (
        type(first) is not bytes
        or type(second) is not bytes
        or len(first) != len(second)
        or not first
        or not second
        or any(digit > 9 for digit in first + second)
        or type(max_states) is not int
        or max_states < 1
        or type(max_period) is not int
        or max_period < 1
    ):
        raise ValueError("invalid reflected period discovery request")
    periods: list[int] = []
    visited = 0
    for source in (first, second):
        seen: dict[bytes, int] = {}
        while source not in seen:
            if not source[0]:
                raise ValueError("reflected source violates the phase guard")
            if visited >= max_states:
                raise ValueError("reflected lasso state budget exceeded")
            seen[source] = len(seen)
            visited += 1
            quiet = int(source[0] < 5)
            successor = two_tick_aperture(source + b"\0", quiet, len(source))
            if not successor[0] or int(successor[0] < 5) != 1 - quiet:
                raise ValueError("reflected source violates the phase guard")
            source = successor
        periods.append(2 * (len(seen) - seen[source]))
    candidate = lcm(*periods)
    if candidate > max_period:
        raise ValueError("reflected candidate period budget exceeded")
    return candidate


def close_reflected_boundary(
    first: bytes,
    second: bytes,
    *,
    width: int,
    period: int,
    max_states: int,
    max_edges: int,
) -> ReflectedBoundaryClosure:
    """Enumerate a source-rooted miter over every ten-digit exterior choice."""
    if (
        type(width) is not int
        or width < 1
        or type(period) is not int
        or period < 4
        or period % 4
        or type(max_states) is not int
        or max_states < 2
        or type(max_edges) is not int
        or max_edges < 1
        or type(first) is not bytes
        or type(second) is not bytes
        or len(first) != len(second)
        or len(first) < width + 1
        or any(digit > 9 for digit in first + second)
    ):
        raise ValueError("invalid reflected boundary closure request")
    if period > max_states:
        raise ValueError("reflected closure state budget exceeded")
    if 10 * period > max_edges:
        raise ValueError("reflected closure edge budget exceeded")
    context = len(first)
    output: list[bytes | None] = [None] * period
    growth: list[int | None] = [None] * period
    states: set[tuple[int, bytes]] = set()
    edges = 0

    def record(phase: int, digits: bytes, quiet: int) -> None:
        if not digits or digits[0] == 0 or int(digits[0] < 5) != quiet:
            raise ValueError("reflected source violates the phase guard")
        projected = digits[: width + 1]
        if len(projected) != width + 1:
            raise ValueError("reflected source does not cover the observation")
        if output[phase] is not None and output[phase] != projected:
            raise ValueError("reflected observation splits at a returning phase")
        if growth[phase] is not None and growth[phase] != 1 - quiet:
            raise ValueError("reflected phase has inconsistent width growth")
        output[phase] = projected
        growth[phase] = 1 - quiet

    queue = deque(enumerate((first, second)))
    states.update(queue)
    while queue:
        phase, source = queue.popleft()
        quiet = int(source[0] < 5)
        record(phase, source, quiet)
        for exterior in range(10):
            if edges >= max_edges:
                raise ValueError("reflected closure edge budget exceeded")
            successor = two_tick_aperture(source + bytes((exterior,)), quiet, context)
            successor_phase = (phase + 2) % period
            record(successor_phase, successor, 1 - quiet)
            edges += 1
            state = (successor_phase, successor)
            if state not in states:
                if len(states) >= max_states:
                    raise ValueError("reflected closure state budget exceeded")
                states.add(state)
                queue.append(state)
    if any(word is None for word in output) or any(bit is None for bit in growth):
        raise ValueError("reflected closure omits a phase")
    return ReflectedBoundaryClosure(
        width,
        period,
        context,
        frozenset(states),
        tuple(word for word in output if word is not None),
        tuple(bit for bit in growth if bit is not None),
        edges,
    )

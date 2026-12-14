"""Ordered cut readout from a checked parent word and relative inward support."""

from __future__ import annotations

from collections import deque
from collections.abc import Sequence
from dataclasses import dataclass

_PERIOD_STRIDE = 4
_CARRY_STATES = 4
_LOW_DIGITS = 0b0000011111
_EVEN_DIGITS = 0b0101010101
_DECIMAL_DIGITS = (1 << 10) - 1


@dataclass(frozen=True, slots=True)
class RelativeRailReadout:
    """Seven ordered response bytes per phase and the actual demanded projections."""

    labels: bytes
    threshold_phases: int
    parity_phases: int
    digit_phases: int


def _threshold(digit: int) -> int:
    return int(digit >= 5)


def _cell(a: int, b: int, c: int) -> int:
    return relative_cell_with_carry(a, b, _threshold(c))


def relative_cell_with_carry(a: int, b: int, carry: int) -> int:
    return (4 * b + 2 * carry + _threshold(2 * (a % 5) + _threshold(b))) % 10


def reflected_parent_ports(
    a: int,
    b: int,
    quiet: int,
    selector: int,
    previous: int,
    current: int,
    next_parity: int,
) -> tuple[int, int, int]:
    """Lift the ordered high pair from a predecessor and its two-tick image.

    The predecessor contributes digits j-2,j-1 and a separately authenticated
    threshold at j. The next rail supplies digits j-1,j and parity at j+1.
    The quiet step moves the receiving column one place toward the units.
    A residual of two selects the upper half of the missing predecessor digit.
    The opposite orientation needs the same selector at the other seam.
    """
    if any(
        type(d) is not int or not 0 <= d < 10 for d in (a, b, previous, current)
    ) or any(
        type(bit) is not int or bit not in (0, 1)
        for bit in (quiet, selector, next_parity)
    ):
        raise ValueError("invalid reflected parent digits or carry")
    base = relative_cell_with_carry(a, b, 0)
    residual = ((previous if quiet else current) - base) % 10
    if residual not in (0, 2) or residual // 2 != selector:
        raise ValueError("reflected successor contradicts its predecessor selector")
    lower = 2 * (a % 5) + _threshold(b)
    upper = 2 * (b % 5) + residual // 2
    left = upper if quiet else lower
    right = current // 2 + 5 * next_parity
    carry = _threshold(left)
    if previous // 2 + 5 * (current & 1) != left or (not quiet and right != upper):
        raise ValueError("reflected successor lost its ordered carry seam")
    return left, right, carry


def _parent_digit(word: bytes, inward: int) -> int:
    a, b, c, d = word
    return _cell(
        _cell(a, b, c),
        _cell(b, c, d),
        relative_cell_with_carry(c, d, inward),
    )


def _next_digit(word: bytes, port: int) -> int:
    _, b, c, d = word
    inward, following = divmod(port, 2)
    return relative_cell_with_carry(
        _cell(b, c, d), relative_cell_with_carry(c, d, inward), following
    )


def _inlet_port(parent_digit: int, digit: int, exterior: int) -> int:
    return 2 * _threshold(digit) + _threshold(_cell(parent_digit, digit, exterior))


def _split_projection(mask: int, selected: int, phase: int, name: str) -> int:
    if mask & selected:
        if mask & (_DECIMAL_DIGITS ^ selected):
            raise ValueError(f"relative {name} support splits at phase {phase}")
        return 0
    return 1


def _exact_digit(mask: int, phase: int) -> int:
    if mask & (mask - 1):
        raise ValueError(f"relative digit support splits at phase {phase}")
    return mask.bit_length() - 1


def _viable_ports(word: Sequence[bytes]) -> bytearray:
    """Remove ports that cannot keep agreeing with the issued parent."""
    count = _CARRY_STATES * len(word)
    predecessors: list[list[int]] = [[] for _ in range(count)]
    live = bytearray(count)
    outgoing: list[tuple[int, ...]] = [()] * count
    for block, row in enumerate(word):
        following = (block + 1) % len(word)
        d = word[following][-1]
        for inward in (0, 1):
            if _parent_digit(row, inward) != d:
                continue
            for bit in (0, 1):
                port = 2 * inward + bit
                node = _CARRY_STATES * block + port
                digit = _next_digit(row, port)
                left = _CARRY_STATES * following + _inlet_port(d, digit, 0)
                right = _CARRY_STATES * following + _inlet_port(d, digit, 5)
                outgoing[node] = (left,) if left == right else (left, right)
                live[node] = 1
                for successor in outgoing[node]:
                    predecessors[successor].append(node)

    degrees = bytearray(sum(live[j] for j in row) for row in outgoing)
    dead = deque(i for i, present in enumerate(live) if present and not degrees[i])
    while dead:
        node = dead.popleft()
        live[node] = 0
        for predecessor in predecessors[node]:
            if live[predecessor]:
                degrees[predecessor] -= 1
                if not degrees[predecessor]:
                    dead.append(predecessor)
    return live


def _close_rail(
    parent: Sequence[bytes],
    domains: Sequence[int],
    entry: int,
    rail: int,
    digits: bytearray,
) -> int:
    word = parent[rail::_PERIOD_STRIDE]
    live = _viable_ports(word)
    count = 0
    digit = entry
    for block, row in enumerate(word):
        phase = rail + _PERIOD_STRIDE * block
        digits[phase] = digit
        left, right = (_inlet_port(row[-1], digit, exterior) for exterior in (0, 5))
        inlet = _CARRY_STATES * block
        admits_left, admits_right = live[inlet + left], live[inlet + right]
        if not (admits_left or admits_right):
            raise ValueError(f"relative port loses the parent guard at phase {phase}")
        if left == right or not admits_right:
            port = left
        elif not admits_left:
            port = right
        else:
            threshold = _split_projection(
                domains[phase], _LOW_DIGITS, phase, "threshold"
            )
            count += 1
            port = right if threshold else left
        digit = _next_digit(row, port)
    if digit != entry:
        raise ValueError(f"relative rail {rail} does not close at its issued entry")
    return count


def solve_relative_rails(
    parent: Sequence[bytes],
    growth: Sequence[int],
    entries: Sequence[int],
    domains: Sequence[int],
) -> RelativeRailReadout:
    """Select four cyclic rails from carry support and the exact entry digits."""
    period = len(parent)
    if (
        not period
        or period % _PERIOD_STRIDE
        or len(growth) != period
        or len(domains) != period
        or len(entries) != _PERIOD_STRIDE
        or any(len(row) != 4 or any(digit > 9 for digit in row) for row in parent)
        or any(bit not in (0, 1) for bit in growth)
        or any(not 0 <= digit <= 9 for digit in entries)
        or any(not 0 < mask <= _DECIMAL_DIGITS for mask in domains)
    ):
        raise ValueError("invalid parent-relative rail support")

    digits = bytearray(period)
    threshold_phases = sum(
        _close_rail(parent, domains, entry, rail, digits)
        for rail, entry in enumerate(entries)
    )
    labels = bytearray()
    parity_phases = 0
    digit_phases = 0
    for phase, (word, bit) in enumerate(zip(parent, growth, strict=True)):
        next_phase = (phase + 1) % period
        digit, next_digit = digits[phase], digits[next_phase]
        next_domain = domains[next_phase]
        if bit:
            low_left, low_right = word[-1], digit
        else:
            low_left, low_right = digit, _exact_digit(domains[phase], phase)
            digit_phases += 1
        if growth[next_phase]:
            parity = _split_projection(next_domain, _EVEN_DIGITS, next_phase, "parity")
            parity_phases += 1
        else:
            parity = _exact_digit(next_domain, next_phase) & 1
        prior = phase - 1
        high_left, high_right, incoming = reflected_parent_ports(
            parent[prior][-2],
            parent[prior][-1],
            1 - growth[prior],
            _threshold(digits[prior]),
            parent[next_phase][-1],
            next_digit,
            parity,
        )
        labels.extend(
            (
                low_left,
                low_right,
                high_left,
                high_right,
                incoming,
                _threshold(low_right),
                bit,
            )
        )
    return RelativeRailReadout(
        bytes(labels), threshold_phases, parity_phases, digit_phases
    )


def joined_ports(
    low: bytes,
    prior: bytes,
    following: bytes,
    position: int,
    growth: int,
    prior_quiet: int,
    *,
    low_start: int = 0,
    prior_start: int = 0,
    following_start: int = 0,
) -> tuple[tuple[int, int], tuple[int, int], int, int, int]:
    """Recover the two cut digits and ordered carries in the physical chart."""
    j = position - prior_start
    k = position - following_start
    i = position - low_start - growth
    low_pair = (low[i], low[i + 1])
    left, right, carry = reflected_parent_ports(
        prior[j - 2],
        prior[j - 1],
        prior_quiet,
        int(prior[j] >= 5),
        following[k - 1],
        following[k],
        following[k + 1] & 1,
    )
    return low_pair, (left, right), carry, int(low_pair[1] >= 5), growth

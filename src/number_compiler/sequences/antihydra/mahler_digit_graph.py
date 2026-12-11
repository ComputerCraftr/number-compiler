"""The finite Mahler digit language, selected by the same physical inlet.

The finite graph is necessary, not an autonomous infinite safety machine.
Its fine partition distinguishes two-step refusal/possible continuation.
"""

from dataclasses import dataclass
from fractions import Fraction
from typing import Final


@dataclass(frozen=True, slots=True)
class DigitSafetyEdge:
    """The exact one-step port and half-open guard for one source residue."""

    source_residue: int
    origin: tuple[int, int]
    destination: int
    carry15: int
    lower: Fraction
    upper: Fraction


def _make_graph() -> tuple[tuple[DigitSafetyEdge, ...], ...]:
    graph: list[tuple[DigitSafetyEdge, ...]] = []
    for state in range(100):
        digit, fraction_digit = divmod(state, 10)
        parity = digit & 1
        edges: list[DigitSafetyEdge] = []
        if fraction_digit < 5:
            for carry in range(5 * parity, min(5 * parity + 5, 8)):
                lower = max(Fraction(fraction_digit, 10), Fraction(carry, 15))
                upper = min(
                    Fraction(fraction_digit + 1, 10),
                    Fraction(carry + 1, 15),
                    Fraction(1, 2),
                )
                if lower >= upper:
                    continue
                for decade in range(2):
                    residue = digit + 10 * decade
                    destination = 10 * ((3 * residue + parity) // 2 % 10)
                    destination += carry - 5 * parity
                    edges.append(
                        DigitSafetyEdge(
                            residue, (state, decade), destination, carry, lower, upper
                        )
                    )
        graph.append(tuple(edges))
    return tuple(graph)


DIGIT_SAFETY_GRAPH: Final = _make_graph()
DIGIT_GRAPH_EDGE_COUNT: Final = sum(map(len, DIGIT_SAFETY_GRAPH))


def select_digit_edge(source: int, tail: Fraction) -> DigitSafetyEdge | None:
    """Select the unique edge from the exact integer and fractional ports."""
    if type(source) is not int or source <= 0 or type(tail) is not Fraction:
        raise ValueError("digit edge requires a positive source and exact fraction")
    if not 0 <= tail < Fraction(1, 2):
        return None
    digit = 10 * tail.numerator // tail.denominator
    carry = 15 * tail.numerator // tail.denominator
    residue = source % 20
    for edge in DIGIT_SAFETY_GRAPH[10 * (residue % 10) + digit]:
        if edge.source_residue == residue and edge.carry15 == carry:
            if not edge.lower <= tail < edge.upper:
                raise ArithmeticError("digit edge lost its half-open source guard")
            return edge
    return None


def _port_status(digit: int, decade: int, cell: int) -> int:
    parity = digit & 1
    if not 50 * parity <= cell < min(75, 50 * (parity + 1)):
        return 0
    following = ((3 * (10 * decade + digit) + parity) // 2) & 1
    lower = 3 * parity + 2 * following
    if 9 * (cell + 1) <= 150 * lower or 9 * cell >= 150 * (lower + 2):
        return 1
    return 2


def _fine_classes() -> tuple[int, ...]:
    labels: list[int] = []
    next_label = 2
    for digit in range(10):
        for fraction_digit in range(5):
            for decade in range(2):
                for subdigit in range(15):
                    status = _port_status(digit, decade, 15 * fraction_digit + subdigit)
                    labels.append(status if status < 2 else next_label)
                    next_label += status == 2
    return tuple(labels)


FINE_PORT_CLASSES: Final = _fine_classes()


def fine_port_class(source: int, tail: Fraction) -> int:
    """The bounded 382-class partition; classes >=2 still need exact guards."""
    if type(source) is not int or source <= 0 or type(tail) is not Fraction:
        raise ValueError("fine port requires a positive source and exact fraction")
    if not 0 <= tail < Fraction(1, 2):
        return 0
    cell = 150 * tail.numerator // tail.denominator
    fraction_digit, subdigit = divmod(cell, 15)
    residue = source % 20
    index = ((residue % 10 * 5 + fraction_digit) * 2 + residue // 10) * 15 + subdigit
    return FINE_PORT_CLASSES[index]

"""The five-reversal units edge and the shared physical padded chart."""

from typing import NamedTuple

from number_compiler.arithmetic.automata.padded_contacts import (
    CLEAR,
    digit_word,
    padded_sheet,
    require_padded_word,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys


def _reflected_digit(left: int, here: int) -> int:
    return 5 * (left % 2) + here // 2


class FiveStagePort(NamedTuple):
    """One reflected first-stage digit with its source and physical carries."""

    left: int
    right: int
    inlet: int
    outlet: int
    digit: int


class FivePairedStage(NamedTuple):
    """Two adjacent first-stage ports and their ordered second-stage output."""

    left: FiveStagePort
    right: FiveStagePort
    second_inlet: int
    second_outlet: int
    digit: int


def five_stage_port(left: int, right: int) -> FiveStagePort:
    """Issue the exact intermediate digit from an ordered decimal pair."""
    if not 0 <= left < 10 or not 0 <= right < 10:
        raise ValueError("five-reversal stage requires decimal digits")
    inlet, outlet = right // 2, left // 2
    return FiveStagePort(left, right, inlet, outlet, 5 * (left % 2) + inlet)


def five_high_face_trim(first: int, second: int) -> int:
    """Trim the ordered high face using its two actual leading digits."""
    a = five_stage_port(first, 0).digit
    b = five_stage_port(second, first).digit
    return 0 if a else 2 if b == 1 else 1


def join_five_stage_ports(left: FiveStagePort, right: FiveStagePort) -> FivePairedStage:
    """Join adjacent first-stage ports without losing their source seam."""
    if (
        left != five_stage_port(left.left, left.right)
        or right != five_stage_port(right.left, right.right)
        or left.right != right.left
    ):
        raise ValueError("five-reversal intermediate stage seam differs")
    inlet, outlet = left.digit // 2, right.digit // 2
    return FivePairedStage(left, right, inlet, outlet, 5 * (right.digit % 2) + inlet)


def five_padded_cell(a: int, b: int, c: int) -> int:
    """Apply two physical ticks with a one-column shift in the raw chart.

    Multiplication splits each digit into remainder 5*(digit mod 2) and
    carry digit//2. Adding the incoming carry gives at most nine. The
    reflected intermediate row puts its digit at i one column to the
    right in the raw chart. Its first nonzero digit determines the new
    units position, even when the following multiplication writes zero
    there. Zero extension keeps the same local rule outside both ends.
    """
    return 5 * (_reflected_digit(b, c) % 2) + _reflected_digit(a, b) // 2


FIVE_PADDED_EDGE_PHASES = tuple(
    map(
        digit_word,
        (
            "512966670",
            "06232966670",
            "565032966670",
            "01467032966670",
            "58667032966670",
            "0696667032966670",
        ),
    )
)
FIVE_PADDED_WAKE = digit_word("32966670")
FIVE_PADDED_MOVER = digit_word("2970")
_TRIM = (0, 1, 0, 2, 0, 1)
_ORIGINS = (0, 0, 1, 1, 3, 3)
FIVE_PADDED_EDGE = FIVE_PADDED_EDGE_PHASES[0]
FIVE_PADDED_LOW_SUFFIX = int("".join(map(str, reversed(FIVE_PADDED_EDGE))))


def verify_padded_edge(ledger: ResourceLedger) -> None:
    """Check the normalized left boundary, including its repeated wake seam."""
    for phase, (before, shift) in enumerate(
        zip(FIVE_PADDED_EDGE_PHASES, _TRIM, strict=True)
    ):
        wraps, phase_after = divmod(phase + 1, len(FIVE_PADDED_EDGE_PHASES))
        after = FIVE_PADDED_EDGE_PHASES[phase_after]
        if _ORIGINS[phase] + shift != _ORIGINS[phase_after] + 4 * wraps:
            raise ArithmeticError("five-reversal units-edge clock does not close")
        inlet = bytes((0,)) + before[: shift + 1]
        reflected = tuple(
            _reflected_digit(a, b) for a, b in zip(inlet, inlet[1:], strict=False)
        )
        if any(reflected[:-1]) or not reflected[-1]:
            raise ArithmeticError("five-reversal units edge lost its actual trim")
        for repeats in (0, 1):
            source = before + FIVE_PADDED_WAKE * repeats + CLEAR * 4
            receiver = bytes(shift) + after + FIVE_PADDED_WAKE * (repeats + wraps)
            output = padded_sheet(source, five_padded_cell, ledger, exterior=0)
            # Authenticate the overlapping one-column intermediate seam at
            # the physical trim, before retaining the source action.
            probe = shift + 2
            left = five_stage_port(source[probe - 2], source[probe - 1])
            right = five_stage_port(source[probe - 1], source[probe])
            ledger.bump(keys.REFLECTED_STRIP_STAGE_CHECKS)
            if join_five_stage_ports(left, right).digit != output[probe]:
                raise ArithmeticError(
                    "five-reversal stage port lost its physical offset"
                )
            require_padded_word(output, receiver)
        # After a nonempty wake, inserting a full motif preserves the
        # two previous digits needed by the stencil. The receiving insertion
        # lies inside its final motif, two columns before the old wake end.
        position = len(before) + len(FIVE_PADDED_WAKE) - shift
        tail_begin = len(after) + wraps * len(FIVE_PADDED_WAKE)
        if position != tail_begin + len(FIVE_PADDED_WAKE) - 2:
            raise ArithmeticError("five-reversal wake insertion changes phase")
    require_padded_word(
        padded_sheet(
            FIVE_PADDED_WAKE[-2:] + FIVE_PADDED_WAKE, five_padded_cell, ledger
        )[-len(FIVE_PADDED_WAKE) :],
        FIVE_PADDED_WAKE[-2:] + FIVE_PADDED_WAKE[:-2],
    )


def five_padded_origin(pairs: int) -> int:
    cycles, phase = divmod(pairs, len(FIVE_PADDED_EDGE_PHASES))
    return 4 * cycles + _ORIGINS[phase]


def physical_padded_start(
    start: int, count: int, pairs: int, width: int, first_packet: int
) -> int | None:
    """Pull the requested band into the checked raw, units-first chart."""
    origin = five_padded_origin(pairs)
    raw = start + origin
    # The edge reads original columns only up to its own displacement. It
    # must still precede the first perturbation. The whole receiving cone
    # must avoid both caps.
    if (
        origin >= first_packet
        or raw - 2 * pairs < len(FIVE_PADDED_EDGE)
        or raw + count > width - 1
    ):
        return None
    # The right raw edge cannot retreat. If the old leading digit is
    # odd, the reflected product puts 5 just beyond it, which carries
    # into the next column. For an even leading digit the reflected
    # digit in its own column is nonzero. It either carries to the
    # right or is 1 and gives a nonzero digit in place.
    return raw

"""Source-conditioned local tensor contraction on the issued Cartier graph."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger

if TYPE_CHECKING:
    from .cartier import CartierSource


_WORK = "xor_rev8_cartier_hermite_work"

_CALLS = "xor_rev8_cartier_hermite_calls"

_RESIDUALS = "xor_rev8_cartier_hermite_residuals"


def cartier_hermite(
    source: CartierSource,
    index: int,
    start: int,
    count: int,
    ledger: ResourceLedger,
    scratch: int,
) -> tuple[int, int]:
    """Contract the signed jet by eliminating offset bits at their source seam.

    The local factor is a two-sheet transfer on (Cartier state, addition
    carry, clipped-prefix comparison). Its jet weights are the Newton/zeta
    endpoint pairing in Z/16: one for the low sheet, (-1)^2^i times the
    Hasse translation for the high sheet. Only the current two-coordinate
    covectors survive; no layered residual graph or digit band is needed.
    """
    generation = index + (source.seed == 3)
    if generation < 2:
        return ((1, 3)[generation] if start == 0 else 0), 0
    active = min(count, max(0, generation - 1 - start))
    if not active:
        return 0, 0
    time = generation - 2
    bound = active - 1
    depth = bound.bit_length()
    transitions = source.transitions
    if not transitions:
        raise ValueError("Hermite contraction requires the issued finite graph")

    with LedgerReservation(ledger, scratch) as reservation:
        reservation.reserve(nodes=512 + 24)
        states = {(0, 0, 0): (1, 0)}
        residuals = 1
        work = 0
        for level in range(depth):
            # The separator is bounded by two outgoing sheets per old state.
            # Reserve their maximum capacity before opening either sheet.
            size = len(states)
            reservation.reserve(nodes=48 * size)
            following: dict[tuple[int, int, int], tuple[int, int]] = {}
            start_bit = (start >> level) & 1
            time_bit = 2 * ((time >> level) & 1)
            bound_bit = (bound >> level) & 1
            sign = -1 if level == 0 else 1
            displacement = (1 << level) & 15
            for (state, carry, comparison), (a, b) in states.items():
                for bit in (0, 1):
                    inlet = start_bit + carry + bit
                    difference = bit - bound_bit
                    key = (
                        transitions[state][time_bit + (inlet & 1)],
                        inlet >> 1,
                        difference if difference else comparison,
                    )
                    x, y = following.get(key, (0, 0))
                    if bit:
                        x += sign * a
                        y += sign * (b - displacement * a)
                    else:
                        x += a
                        y += b
                    x &= 15
                    y &= 15
                    if x or y:
                        following[key] = x, y
                    else:
                        following.pop(key, None)
                work += 2
            states = following
            residuals += len(states)
            reservation.release(nodes=24 * (3 * size - len(states)))
        # For the fixed high bits compose each tail over the finite state
        # graph once. Only the two possible carry sheets need a tail map.
        maps: dict[int, bytes] = {}
        tables = tuple(
            bytes([row[port] for row in transitions] + [0] * (256 - len(transitions)))
            for port in range(4)
        )
        for carry in {carry for _, carry, cmp in states if cmp <= 0}:
            position = (start >> depth) + carry
            tail = time >> depth
            image = bytes(range(len(transitions)))
            # Once both receiving sheets have fixed high inlets, long
            # constant port runs are finite Cartier actions. Power the
            # action rather than visiting every bit of the coordinate.
            # Dense port words stay on the previous cheap byte transfer.
            span = (tail | position).bit_length()
            boundaries = (
                ((tail ^ (tail >> 1)) | (position ^ (position >> 1)))
                if span > 64
                else 0
            )
            if boundaries and 4 * boundaries.bit_count() < span:
                while boundaries:
                    length = (boundaries & -boundaries).bit_length()
                    table = tables[2 * (tail & 1) + (position & 1)]
                    if length < 16:
                        for _ in range(length):
                            image = image.translate(table)
                            work += len(transitions)
                    else:
                        power = length
                        while power:
                            if power & 1:
                                image = image.translate(table)
                                work += len(transitions)
                            power >>= 1
                            if power:
                                table = table.translate(table)
                                work += 256
                    tail >>= length
                    position >>= length
                    boundaries >>= length
            else:
                while tail or position:
                    image = image.translate(tables[2 * (tail & 1) + (position & 1)])
                    work += len(transitions)
                    tail >>= 1
                    position >>= 1
            maps[carry] = image
        a = b = 0
        for (state, carry, cmp), (x, y) in states.items():
            if cmp <= 0:
                digit = source.outputs[maps[carry][state]]
                a += digit * x
                b += digit * y
            work += 1
        ledger.bump(_RESIDUALS, residuals)
        ledger.bump(_WORK, work)
        ledger.bump(_CALLS, 1)
        return a & 15, b & 15

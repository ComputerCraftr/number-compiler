"""Directed numeric carry-port observers for a witnessed finite ring action.

These sums do not issue a source or replace the ordered emission stream. An
owner must separately authenticate the return, chart, and complete chronology.
"""

from __future__ import annotations

from dataclasses import dataclass

PortVector = tuple[int, ...]
PortChannels = tuple[PortVector, PortVector, PortVector, PortVector]


def _rotate(values: PortVector, shift: int) -> PortVector:
    offset = shift % len(values)
    return values[offset:] + values[:offset]


@dataclass(frozen=True, slots=True)
class DirectedPortSums:
    """Four fixed-width sums with their directed return frame.

    Channels are c1,c2,r1,r2, where each r is the unmultiplied radix
    remainder. Duration counts paired actions; it is not an event ID.
    """

    multiplier: int
    duration: int
    rotation: int
    complement: bool
    channels: PortChannels

    def __post_init__(self) -> None:
        if type(self.multiplier) is not int or self.multiplier not in (2, 5):
            raise ValueError("unsupported decimal multiplier")
        if type(self.duration) is not int or self.duration < 0:
            raise ValueError("invalid action duration")
        if type(self.rotation) is not int or type(self.complement) is not bool:
            raise ValueError("invalid directed return frame")
        if type(self.channels) is not tuple or len(self.channels) != 4:
            raise ValueError("exactly four port channels are required")
        width = len(self.channels[0])
        if not width or any(
            type(row) is not tuple or len(row) != width for row in self.channels
        ):
            raise ValueError("port channels must have one positive shared width")
        limits = self.ceilings
        for row, limit in zip(self.channels, limits, strict=True):
            if any(
                type(value) is not int or not 0 <= value <= self.duration * limit
                for value in row
            ):
                raise ValueError("port sum exceeds its physical domain")
        object.__setattr__(self, "rotation", self.rotation % width)

    @property
    def ceilings(self) -> tuple[int, int, int, int]:
        carry = self.multiplier - 1
        remainder = 10 // self.multiplier - 1
        return carry, carry, remainder, remainder

    def then(self, other: DirectedPortSums) -> DirectedPortSums:
        """Compose chronological frames, transporting the later observer."""
        if type(other) is not DirectedPortSums:
            raise TypeError("a directed port observer is required")
        if self.multiplier != other.multiplier or len(self.channels[0]) != len(
            other.channels[0]
        ):
            raise ValueError("directed port observer domain mismatch")
        result: list[PortVector] = []
        for left, right, limit in zip(
            self.channels, other.channels, self.ceilings, strict=True
        ):
            directed = _rotate(right, self.rotation)
            result.append(
                tuple(
                    a + (other.duration * limit - b if self.complement else b)
                    for a, b in zip(left, directed, strict=True)
                )
            )
        c1, c2, r1, r2 = result
        return DirectedPortSums(
            self.multiplier,
            self.duration + other.duration,
            self.rotation + other.rotation,
            self.complement != other.complement,
            (c1, c2, r1, r2),
        )

    def parity(self) -> PortChannels:
        """Project numeric sums mod 2; chronology is not recoverable here."""
        c1, c2, r1, r2 = (tuple(value % 2 for value in row) for row in self.channels)
        return c1, c2, r1, r2

    def then_parity(self, other: DirectedPortSums) -> PortChannels:
        """Compose the F2 observer with the complement-duration twist."""
        if type(other) is not DirectedPortSums:
            raise TypeError("a directed port observer is required")
        if self.multiplier != other.multiplier or len(self.channels[0]) != len(
            other.channels[0]
        ):
            raise ValueError("directed port observer domain mismatch")
        result: list[PortVector] = []
        for left, right, limit in zip(
            self.channels, other.channels, self.ceilings, strict=True
        ):
            correction = int(
                self.complement and other.duration % 2 == 1 and limit % 2 == 1
            )
            result.append(
                tuple(
                    (a % 2) ^ (b % 2) ^ correction
                    for a, b in zip(left, _rotate(right, self.rotation), strict=True)
                )
            )
        c1, c2, r1, r2 = result
        return c1, c2, r1, r2

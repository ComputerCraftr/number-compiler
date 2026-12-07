"""Source-bound sparse reflected packets for XOR with tripled octal reversal."""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from itertools import pairwise

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import iter_digits_lsd
from number_compiler.resources.ledger import ResourceLedger

_SOURCE_DIGITS = "xor_rev8_contact_source_digits"
_LOCAL_LAWS = "xor_rev8_contact_local_laws"
_BAND_DIGITS = "xor_rev8_contact_band_digits"
_MIN_EDGE = 4
_MIN_STATION_SPACING = 4
_MIN_MOVER_SPACING = 5


def _check_local_laws(ledger: ResourceLedger) -> None:
    """Check all legal five-column contexts for every remote carry.

    On the first sweep, a digit 6 or 7 sends carry 2 and all others
    send carry 0. On the reverse sweep the next three digits reset any
    remote carry. Thus a five-column window determines this output and
    its successor for every legal surrounding source.
    """
    # One five-cell neighborhood contains at most one mover. Station
    # separation allows a single stationary site or the two endpoints.
    # Generate that exact language directly, including their overlaps.
    station_masks = (0, 1, 2, 4, 8, 16, 17)
    mover_masks = (0, 1, 2, 4, 8, 16)
    for station in station_masks:
        for mover in mover_masks:
            digits = tuple(
                int(bool(station & (1 << index))) + 6 * int(bool(mover & (1 << index)))
                for index in range(5)
            )
            _check_local_window(digits, ledger)


def _check_local_window(digits: tuple[int, ...], ledger: ResourceLedger) -> None:
    """Check both physical carry ports of one generated local context."""
    first = tuple((3 * digits[i] + 2 * (digits[i - 1] >= 6)) % 8 for i in range(1, 5))
    expected = (digits[2] & 1) ^ (6 if digits[0] >= 6 else 0)
    carries: list[int] = []
    for inlet in range(3):
        carry = inlet
        for digit in reversed(first[1:]):
            carry = (3 * digit + carry) // 8
        carries.append(carry)
        actual = digits[1] ^ ((3 * first[0] + carry) % 8)
        if actual != expected:
            raise ArithmeticError("octal contact output law failed")
    if len(set(carries)) != 1:
        raise ArithmeticError("octal contact carry does not reset")
    ledger.bump(_LOCAL_LAWS)


@dataclass(frozen=True, slots=True)
class ContactSource:
    """One initial high word with stationary sites and ordered moving packets."""

    seed: int
    width: int
    movers: tuple[int, ...]
    stations: tuple[int, ...] | range

    def binding(self) -> tuple[object, ...]:
        return self.seed, self.width, self.movers, self.stations

    @property
    def retained_nodes(self) -> int:
        station_nodes = 3 if isinstance(self.stations, range) else len(self.stations)
        return station_nodes + len(self.movers) + 3

    def covers(self, index: int) -> bool:
        """Prove both opposed source bands stay separated through this tick."""
        index = require_integer(index, "octal contact index", 0)
        pairs = index // 2
        moving = self.movers[-1] + 2 * pairs
        last = max(moving, self.stations[-1])
        return (
            2 * self.stations[-1] + 3 < self.width and 2 * last + 3 < self.width + pairs
        )

    def bit_length(self, index: int) -> int:
        if not self.covers(index):
            raise ValueError("octal contact leaves its protected physical frame")
        return 3 * (self.width + index // 2 - 1) + 1

    def _station_band(
        self, result: list[int], start: int, origin: int, step: int
    ) -> None:
        first = (start - origin) * step
        last = (start + len(result) - 1 - origin) * step
        selected: range | tuple[int, ...]
        if isinstance(self.stations, range):
            stations = self.stations
            begin = max(
                0,
                (min(first, last) - stations.start + stations.step - 1)
                // stations.step,
            )
            end = min(
                len(stations), (max(first, last) - stations.start) // stations.step + 1
            )
            selected = range(
                stations.start + begin * stations.step,
                stations.start + max(begin, end) * stations.step,
                stations.step,
            )
        else:
            begin = bisect_left(self.stations, min(first, last))
            end = bisect_left(self.stations, max(first, last) + 1)
            selected = self.stations[begin:end]
        digit = 1 if step < 0 else 3
        for position in selected:
            result[origin - start + step * position] = digit

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        index = require_integer(index, "octal contact index", 0)
        start = require_integer(start, "octal digit coordinate", 0)
        count = require_integer(count, "octal band width", 1, 4096)
        if type(ledger) is not ResourceLedger:
            raise TypeError("octal contact needs its source work ledger")
        if not self.covers(index):
            raise ValueError("octal contact leaves its protected physical frame")
        pairs, odd = divmod(index, 2)
        displacement = 2 * pairs
        width = self.width + pairs
        origin = width - 1
        stop = start + count
        result = [0] * count
        self._station_band(result, start, origin, -1)
        if start <= origin < stop:
            result[origin - start] = 1
        first = bisect_left(self.movers, origin - stop + 1 - displacement)
        last = bisect_left(self.movers, origin - start + 1 - displacement)
        for position in self.movers[first:last]:
            result[origin - position - displacement - start] ^= 6
        if odd:
            # The interleaved sweep triples the stationary digits. A coincident
            # mover contributes another 18 and always sends carry 2 onward.
            self._station_band(result, start, 0, 1)
            if start == 0:
                result[0] = 3
            first = bisect_left(self.movers, start - displacement - 1)
            last = bisect_left(self.movers, stop - displacement)
            for moving in self.movers[first:last]:
                for position in (moving + displacement, moving + displacement + 1):
                    if start <= position < stop:
                        result[position - start] = (result[position - start] + 2) % 8
        ledger.bump(_BAND_DIGITS, count)
        return tuple(result)


def issue_contact(
    seed: int, index: int, ledger: ResourceLedger, scratch: int
) -> ContactSource | None:
    """Check a sparse physical source and its ordered two-step contact law."""
    seed = require_integer(seed, "octal contact seed", 1)
    index = require_integer(index, "octal contact index", 0)
    if type(ledger) is not ResourceLedger:
        raise TypeError("octal contact needs its source work ledger")
    width = (seed.bit_length() + 2) // 3
    padding = ((seed & -seed).bit_length() - 1) // 3
    farthest = width - 1 - padding
    if 2 * farthest + 3 >= width:
        return None
    # The bit valuation already proves the omitted octal zeros and preserves
    # the physical width. Scan only the occupied prefix in its original chart.
    with ledger.reservation(scratch, nodes=2 * (farthest + 1) + 300):
        digits = bytearray(iter_digits_lsd(seed >> (3 * padding), 8))
        digits.reverse()
        ledger.bump(_SOURCE_DIGITS, len(digits))
        if digits[0] != 1 or any(digit not in (0, 1, 6) for digit in digits):
            return None
        movers = tuple(i for i, digit in enumerate(digits[1:], 1) if digit == 6)
        if (
            not movers
            or movers[0] < _MIN_EDGE
            or any(
                right - left < _MIN_MOVER_SPACING
                for left, right in zip(movers, movers[1:], strict=False)
            )
        ):
            return None
        positions = tuple(i for i, digit in enumerate(digits[1:], 1) if digit == 1)
        if not positions or positions[0] <= movers[-1]:
            return None
        first, last = positions[0], positions[-1]
        pitch = positions[1] - first if len(positions) > 1 else 0
        regular = len(positions) >= 8
        for left, right in pairwise(positions):
            gap = right - left
            if gap < _MIN_STATION_SPACING:
                return None
            regular = regular and gap == pitch
        stations = range(first, last + pitch, pitch) if regular else positions
        source = ContactSource(seed, width, movers, stations)
        if not source.covers(index):
            return None
        _check_local_laws(ledger)
        return source

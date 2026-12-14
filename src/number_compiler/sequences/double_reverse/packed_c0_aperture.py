"""Source-issued bounded LSD frontier for the protected decimal C0 chart."""

from __future__ import annotations

from dataclasses import dataclass
from sys import getsizeof

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import double_reverse as _keys
from number_compiler.sequences.double_reverse.temporal_mixed_adic_consumer import (
    source_entry_word,
)

_CELLS = 896
_EXCEPTION_COUNT = 6
_STARTUP_STEPS = 9
_STARTUP_WIDTH = 5
_STARTUP_PHASE = 1
_ROLLING_MASK_BITS = 10 * 10
_WORKSPACE_WORDS = 512
_ALL = (1 << 10) - 1
_ZERO = 1
_UNKNOWN = 10
_EXCEPTION = 11
_FREE = 65535
_CELL_LIMIT = 8 * 1024 * 1024


def _get(frontier: bytearray, position: int, width: int, cells: int) -> int:
    if position < 0 or position >= width:
        return _ZERO
    if position >= cells:
        return _ALL
    code = (frontier[position // 2] >> (4 * (position % 2))) & 15
    if code < 10:
        return 1 << code
    if code == _UNKNOWN:
        return _ALL
    if code != _EXCEPTION:
        raise ArithmeticError("invalid frontier tag")
    for slot in range(_EXCEPTION_COUNT):
        start = len(frontier) - 4 * (_EXCEPTION_COUNT - slot)
        if int.from_bytes(frontier[start : start + 2], "little") == position:
            return int.from_bytes(frontier[start + 2 : start + 4], "little")
    raise ArithmeticError("missing frontier exception")


def _set(frontier: bytearray, position: int, mask: int) -> None:
    index = position // 2
    shift = 4 * (position % 2)
    previous = (frontier[index] >> shift) & 15
    if previous == _EXCEPTION:
        for slot in range(_EXCEPTION_COUNT):
            start = len(frontier) - 4 * (_EXCEPTION_COUNT - slot)
            if int.from_bytes(frontier[start : start + 2], "little") == position:
                frontier[start : start + 2] = b"\xff\xff"
                break
        else:
            raise ArithmeticError("missing frontier exception")
    if mask == _ALL:
        code = _UNKNOWN
    elif mask > 0 and mask & (mask - 1) == 0:
        code = mask.bit_length() - 1
    elif 0 < mask < _ALL:
        for slot in range(_EXCEPTION_COUNT):
            start = len(frontier) - 4 * (_EXCEPTION_COUNT - slot)
            if int.from_bytes(frontier[start : start + 2], "little") == _FREE:
                frontier[start : start + 2] = position.to_bytes(2, "little")
                frontier[start + 2 : start + 4] = mask.to_bytes(2, "little")
                break
        else:
            raise ValueError("packed C0 frontier exceeds six exception slots")
        code = _EXCEPTION
    else:
        raise ArithmeticError("empty or malformed frontier mask")
    frontier[index] = (frontier[index] & ~(15 << shift)) | (code << shift)


def _action(left: int, center: int, right: int) -> int:
    """Apply G to every admitted triple while retaining center correlation."""
    if left == center == right == _ALL:
        return _ALL
    if not (left & (left - 1) or center & (center - 1) or right & (right - 1)):
        left_digit = left.bit_length() - 1
        digit = center.bit_length() - 1
        right_digit = right.bit_length() - 1
        part = left_digit % 5
        h = 0 if part < 2 else (int(digit >= 5) if part == 2 else 1)
        return 1 << ((4 * digit + 2 * int(right_digit >= 5) + h) % 10)
    result = 0
    for digit in range(10):
        if not center & (1 << digit):
            continue
        for left_digit in range(10):
            if not left & (1 << left_digit):
                continue
            part = left_digit % 5
            h = 0 if part < 2 else (int(digit >= 5) if part == 2 else 1)
            if right & 31:
                result |= 1 << ((4 * digit + h) % 10)
            if right & 992:
                result |= 1 << ((4 * digit + 2 + h) % 10)
    return result


def _quartet(frontier: bytearray, width: int, cells: int) -> int:
    prior_e = _ZERO
    current_e = _action(
        _ZERO, _get(frontier, 0, width, cells), _get(frontier, 1, width, cells)
    )
    previous = _get(frontier, 0, width, cells)
    current = _get(frontier, 1, width, cells)
    following = _get(frontier, 2, width, cells)
    _set(frontier, 0, 1 << 2)
    count = 1
    for position in range(1, min(width + 1, cells)):
        next_e = _action(previous, current, following)
        previous, current, following = (
            current,
            following,
            _get(frontier, position + 2, width, cells),
        )
        _set(frontier, position, _action(prior_e, current_e, next_e))
        prior_e, current_e = current_e, next_e
        count += 2
    if width + 1 < cells:
        _set(frontier, width + 1, 1 << 1)
    return count


def _quiet_pair(frontier: bytearray, width: int, cells: int) -> int:
    previous = _ZERO
    current = _get(frontier, 0, width, cells)
    following = _get(frontier, 1, width, cells)
    limit = min(width, cells)
    for position in range(limit):
        result = _action(previous, current, following)
        previous, current, following = (
            current,
            following,
            _get(frontier, position + 2, width, cells),
        )
        _set(frontier, position, result)
    return limit


@dataclass(frozen=True, slots=True)
class PackedC0Aperture:
    """Immutable issued suffix in LSD-first nibble order and its physical clock."""

    seed: int
    generation: int
    width: int
    phase: int
    digit_count: int
    packed_digits: bytes
    source_generation: int
    source_cells: int
    physical_prefix_steps: int
    quartet_sweeps: int
    quiet_pairs: int
    mask_evaluations: int
    charged_cells: int
    frontier_payload_bytes: int
    frontier_object_bytes: int
    live_payload_bits: int

    def digit(self, position: int) -> int:
        if type(position) is not int or not 0 <= position < self.digit_count:
            raise IndexError(position)
        return (self.packed_digits[position // 2] >> (4 * (position % 2))) & 15


def issue_packed_c0_aperture(
    seed: int,
    generation: int,
    *,
    max_steps: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    retained_cells: int = _CELLS,
) -> PackedC0Aperture | None:
    """Issue the seed-1 C0 low frontier, or refuse outside exact bounds."""
    if any(
        type(value) is not int
        for value in (seed, generation, max_steps, max_state_bits, retained_cells)
    ):
        raise TypeError("packed C0 aperture requires integer source and limits")
    if type(ledger) is not ResourceLedger:
        raise TypeError("packed C0 aperture requires its query ledger")
    if seed != 1 or generation < _STARTUP_STEPS or max_steps < _STARTUP_STEPS:
        return None
    if retained_cells not in (252, _CELLS):
        raise ValueError("unsupported C0 aperture geometry")
    frontier_bytes = retained_cells // 2 + 4 * _EXCEPTION_COUNT
    quartets, tail = divmod(generation - _STARTUP_STEPS, 4)
    # The array's trailing byte, the startup word and the rolling masks
    # can coexist. Python object overhead belongs to the ledger reservation.
    startup_bits = 4 * _STARTUP_WIDTH
    live_bits = (frontier_bytes + 1) * 8 + _ROLLING_MASK_BITS + startup_bits
    if tail not in (0, 2) or live_bits > max_state_bits:
        return None
    full_quartets = min(quartets, (retained_cells - _STARTUP_WIDTH) // 2)
    # The first quartet that crosses the retained edge is clipped. Its
    # predecessor is the last complete physical row admitted by max_steps.
    prefix = _STARTUP_STEPS + 4 * full_quartets
    if tail and _STARTUP_WIDTH + 2 * quartets <= retained_cells:
        prefix += 2
    if prefix > max_steps:
        return None
    bounded_quartets = min(quartets, (retained_cells - _STARTUP_WIDTH + 1) // 2)
    estimated = (
        19
        + 11 * bounded_quartets
        + 2 * bounded_quartets * (bounded_quartets - 1)
        + (2 * retained_cells - 1) * (quartets - bounded_quartets)
        + (min(5 + 2 * quartets, retained_cells) if tail else 0)
    )
    endpoint_writes = quartets + full_quartets
    if estimated + endpoint_writes + retained_cells > _CELL_LIMIT:
        return None
    owner = ledger.register("C0-packed-frontier-workspace", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        # The packed array, exception slots, rolling Python integers, issued
        # source and small result buffers all fit within this bounded envelope.
        scratch.reserve(nodes=_WORKSPACE_WORDS, entries=1)
        issued = source_entry_word(
            seed, _STARTUP_STEPS, max_state_bits=min(4096, max_state_bits)
        )
        if issued is None:
            return None
        entry, digits, source_cells = issued
        if (
            entry.generation != _STARTUP_STEPS
            or entry.phase != _STARTUP_PHASE
            or len(digits) != _STARTUP_WIDTH
        ):
            return None
        frontier = bytearray(frontier_bytes)
        for slot in range(_EXCEPTION_COUNT):
            start = len(frontier) - 4 * (_EXCEPTION_COUNT - slot)
            frontier[start : start + 2] = b"\xff\xff"
        for index, digit in enumerate(digits):
            _set(frontier, index, 1 << digit)
        width = len(digits)
        evaluations = source_cells
        completed_quartets = 0
        completed_pairs = 0
        try:
            for _ in range(quartets):
                evaluations += _quartet(frontier, width, retained_cells)
                completed_quartets += 1
                width += 2
            if tail:
                evaluations += _quiet_pair(frontier, width, retained_cells)
                completed_pairs += 1
        finally:
            ledger.bump(_keys.DOUBLE_REVERSE_C0_PACKED_QUARTETS, completed_quartets)
            ledger.bump(_keys.DOUBLE_REVERSE_C0_PACKED_QUIET_PAIRS, completed_pairs)
            ledger.bump(_keys.DOUBLE_REVERSE_C0_PACKED_CELL_EVALUATIONS, evaluations)
            previous_peak = ledger.counters.get(
                _keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS, 0
            )
            if live_bits > previous_peak:
                ledger.bump(
                    _keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS,
                    live_bits - previous_peak,
                )
        if evaluations != estimated:
            raise ArithmeticError("packed C0 frontier work accounting changed")
        known = 0
        while known < min(width, retained_cells):
            if _get(frontier, known, width, retained_cells).bit_count() != 1:
                break
            known += 1
        if known < 1:
            return None
        # A partial final byte uses only its low nibble.
        packed_length = (known + 1) // 2
        if known % 2:
            frontier[packed_length - 1] &= 15
        object_bytes = getsizeof(frontier)
        del frontier[packed_length:]
        allocation = getsizeof(frontier) - getsizeof(bytearray())
        live_bits = max(live_bits, 8 * (allocation + packed_length) + startup_bits)
        previous_peak = ledger.counters.get(
            _keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS, 0
        )
        if live_bits > previous_peak:
            ledger.bump(
                _keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS,
                live_bits - previous_peak,
            )
        if live_bits > max_state_bits:
            return None
        scanned_cells = known + int(known < min(width, retained_cells))
        return PackedC0Aperture(
            seed,
            generation,
            width,
            (entry.phase + generation - 9) % 4,
            known,
            bytes(frontier),
            entry.generation,
            source_cells,
            prefix,
            quartets,
            int(bool(tail)),
            evaluations,
            evaluations + endpoint_writes + scanned_cells,
            frontier_bytes,
            object_bytes,
            live_bits,
        )

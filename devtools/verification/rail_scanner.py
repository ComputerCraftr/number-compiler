"""Bounded literal screening of the two physical decimal reversal rails.

All returned matches and periods describe the requested finite window only.
A missing cut is encoded by 255, not as a decimal digit.
"""

import struct
from dataclasses import dataclass
from typing import Literal

from number_compiler.sequences.double_reverse.packed_c0_aperture import (
    reverse_double_digits,
)

MISSING = 255
Rail = Literal["near", "far"]


@dataclass(frozen=True)
class RailScan:
    seed: int
    ticks: int
    cuts: tuple[int, ...]
    near: dict[int, bytes]
    far: dict[int, bytes]
    digit_ops: int
    widths: bytes | None = None

    def width_at(self, tick: int) -> int:
        """Read an explicitly recorded width from the packed trace."""
        if self.widths is None:
            raise ValueError("physical widths were not recorded")
        if type(tick) is not int or not 0 <= tick <= self.ticks:
            raise ValueError("invalid width tick")
        return int(struct.unpack_from("=Q", self.widths, tick * 8)[0])


def _natural(value: int, name: str, *, positive: bool = False) -> None:
    if type(value) is not int or value < int(positive):
        raise ValueError(
            f"{name} must be a {'positive' if positive else 'nonnegative'} integer"
        )


def _source(seed: int, max_digit_ops: int) -> bytes:
    digits: list[int] = []
    value = seed
    while value:
        if len(digits) >= max_digit_ops:
            raise ValueError("rail source exceeds digit-operation budget")
        value, digit = divmod(value, 10)
        digits.append(digit)
    if not digits:
        if max_digit_ops == 0:
            raise ValueError("rail source exceeds digit-operation budget")
        digits.append(0)
    return bytes(digits)


# Derive both byte lanes from the production one-column action. Each
# emitted residue is even and at most eight, so adding the incoming bit
# cannot carry into a neighbouring byte.
_COLUMNS = tuple(reverse_double_digits((digit,)) for digit in range(10))
_RESIDUES = bytes(column[0] for column in _COLUMNS) + bytes(246)
_CARRIES = bytes(len(column) - 1 for column in _COLUMNS) + bytes(246)


def _physical_next(row: bytes) -> bytes:
    digits = row[::-1]
    residues = int.from_bytes(digits.translate(_RESIDUES), "little")
    carries = int.from_bytes(digits.translate(_CARRIES), "little")
    emitted = (residues + (carries << 8)).to_bytes(len(row) + 1, "little")
    return emitted.rstrip(b"\x00") or b"\x00"


def scan_rails(
    seed: int,
    ticks: int,
    cuts: tuple[int, ...],
    *,
    max_digit_ops: int,
    max_trace_bytes: int,
    record_widths: bool = False,
) -> RailScan:
    """Read one-based near/far rails at physical ticks 0 through ticks."""
    _natural(seed, "seed")
    _natural(ticks, "ticks")
    _natural(max_digit_ops, "max_digit_ops")
    _natural(max_trace_bytes, "max_trace_bytes")
    if type(record_widths) is not bool:
        raise ValueError("record_widths must be a boolean")
    if type(cuts) is not tuple or any(type(c) is not int or c < 1 for c in cuts):
        raise ValueError("cuts must be a tuple of positive integers")
    if len(set(cuts)) != len(cuts):
        raise ValueError("cuts must be distinct")
    trace_bytes = (2 * len(cuts) + (8 if record_widths else 0)) * (ticks + 1)
    if trace_bytes > max_trace_bytes:
        raise ValueError("rail trace exceeds byte budget")
    near = {c: bytearray([MISSING]) * (ticks + 1) for c in cuts}
    far = {c: bytearray([MISSING]) * (ticks + 1) for c in cuts}
    row = _source(seed, max_digit_ops)
    work = len(row)
    widths = bytearray(8 * (ticks + 1)) if record_widths else None
    for tick in range(ticks + 1):
        if widths is not None:
            if len(row) >= 1 << 64:
                raise ValueError("physical width exceeds packed representation")
            struct.pack_into("=Q", widths, 8 * tick, len(row))
        for cut in cuts:
            if cut <= len(row):
                low, high = row[cut - 1], row[-cut]
                near[cut][tick], far[cut][tick] = (
                    (high, low) if tick % 2 else (low, high)
                )
        if tick == ticks:
            break
        if len(row) > max_digit_ops - work:
            raise ValueError("rail evolution exceeds digit-operation budget")
        work += len(row)
        row = _physical_next(row)
    return RailScan(
        seed,
        ticks,
        cuts,
        {c: bytes(v) for c, v in near.items()},
        {c: bytes(v) for c, v in far.items()},
        work,
        bytes(widths) if widths is not None else None,
    )


@dataclass(frozen=True)
class RailWindow:
    """A bounded trace indexed relative to its explicit starting tick."""

    seed: int
    start: int
    stop: int
    cuts: tuple[int, ...]
    near: dict[int, bytes]
    far: dict[int, bytes]
    digit_ops: int


def scan_rails_window(
    seed: int,
    start: int,
    stop: int,
    cuts: tuple[int, ...],
    *,
    max_digit_ops: int,
    max_trace_bytes: int,
) -> RailWindow:
    """Replay from zero while retaining only the inclusive requested window."""
    for name, value in (
        ("seed", seed),
        ("start", start),
        ("stop", stop),
        ("max_digit_ops", max_digit_ops),
        ("max_trace_bytes", max_trace_bytes),
    ):
        _natural(value, name)
    if start > stop:
        raise ValueError("window start exceeds stop")
    if type(cuts) is not tuple or any(type(c) is not int or c < 1 for c in cuts):
        raise ValueError("cuts must be a tuple of positive integers")
    if len(set(cuts)) != len(cuts):
        raise ValueError("cuts must be distinct")
    span = stop - start + 1
    if 2 * len(cuts) * span > max_trace_bytes:
        raise ValueError("rail trace exceeds byte budget")
    near = {cut: bytearray([MISSING]) * span for cut in cuts}
    far = {cut: bytearray([MISSING]) * span for cut in cuts}
    row = _source(seed, max_digit_ops)
    work = len(row)
    for tick in range(stop + 1):
        if tick >= start:
            for cut in cuts:
                if cut <= len(row):
                    low, high = row[cut - 1], row[-cut]
                    near[cut][tick - start], far[cut][tick - start] = (
                        (high, low) if tick % 2 else (low, high)
                    )
        if tick == stop:
            break
        if len(row) > max_digit_ops - work:
            raise ValueError("rail evolution exceeds digit-operation budget")
        work += len(row)
        row = _physical_next(row)
    return RailWindow(
        seed,
        start,
        stop,
        cuts,
        {cut: bytes(value) for cut, value in near.items()},
        {cut: bytes(value) for cut, value in far.items()},
        work,
    )


@dataclass(frozen=True)
class PeriodScreen:
    period: int
    compared: int
    mismatches: int
    first_mismatch: int | None
    last_mismatch: int | None
    observed_start: int | None


def period_ladder(
    scan: RailScan, cut: int, rail: Rail, periods: tuple[int, ...]
) -> tuple[PeriodScreen, ...]:
    """Report comparisons separated by each requested physical-tick period."""
    if rail not in ("near", "far"):
        raise ValueError("rail must be near or far")
    trace = getattr(scan, rail)[cut]
    result: list[PeriodScreen] = []
    for period in periods:
        _natural(period, "period", positive=True)
        mismatches: list[int] = []
        valid: list[int] = []
        for tick in range(max(0, len(trace) - period)):
            if trace[tick] != MISSING and trace[tick + period] != MISSING:
                valid.append(tick)
                if trace[tick] != trace[tick + period]:
                    mismatches.append(tick)
        observed = (
            None
            if not valid or (mismatches and mismatches[-1] == valid[-1])
            else (mismatches[-1] + 1 if mismatches else valid[0])
        )
        result.append(
            PeriodScreen(
                period,
                len(valid),
                len(mismatches),
                mismatches[0] if mismatches else None,
                mismatches[-1] if mismatches else None,
                observed,
            )
        )
    return tuple(result)


@dataclass(frozen=True)
class ShiftScreen:
    compared: int
    mismatches: int
    first_mismatch: int | None
    last_mismatch: int | None
    first_tick: int | None
    last_tick: int | None


def compare_shifted(
    left: RailScan,
    right: RailScan,
    cut_left: int,
    cut_right: int,
    tick_shift: int,
    *,
    rail_left: Rail = "near",
    rail_right: Rail = "near",
) -> ShiftScreen:
    """Compare left[t] to right[t + tick_shift] over their finite overlap."""
    if type(tick_shift) is not int:
        raise ValueError("tick_shift must be an integer")
    if rail_left not in ("near", "far") or rail_right not in ("near", "far"):
        raise ValueError("rail must be near or far")
    a, b = getattr(left, rail_left)[cut_left], getattr(right, rail_right)[cut_right]
    valid: list[int] = []
    errors: list[int] = []
    for t in range(max(0, -tick_shift), min(len(a), len(b) - tick_shift)):
        if a[t] != MISSING and b[t + tick_shift] != MISSING:
            valid.append(t)
            if a[t] != b[t + tick_shift]:
                errors.append(t)
    return ShiftScreen(
        len(valid),
        len(errors),
        errors[0] if errors else None,
        errors[-1] if errors else None,
        valid[0] if valid else None,
        valid[-1] if valid else None,
    )

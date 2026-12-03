"""Authenticate a fixed-pitch packet train against one exact decimal source."""

from __future__ import annotations

from collections.abc import Sequence

from number_compiler.resources.ledger import LedgerReservation

from .padded_contacts import CLEAR, background_end, matches


def fixed_train_geometry(
    digits: Sequence[int],
    source: int,
    begin: int,
    word: bytes,
    first: int,
    end: int,
    station: bytes,
    scratch: LedgerReservation,
    *,
    interior_begin: int,
    min_stations: int,
) -> tuple[int, int] | None:
    """Check all stations and clear columns with one packed equality.

    The digit reads propose geometry only. The numerical comparison certifies
    the entire source interval, including the leading word and final quiet gap.
    """
    station_width = len(station)
    min_pitch = station_width + 4
    if (
        begin < interior_begin
        or end - first < (min_stations - 1) * min_pitch + station_width
        or station[-1:] == CLEAR
        or not matches(digits, first, station, end)
    ):
        return None
    second = background_end(digits, first + station_width, end)
    pitch = second - first
    if (
        pitch < min_pitch
        or end - first < (min_stations - 1) * pitch + station_width
        or not matches(digits, second, station, end)
    ):
        return None
    last_end = end
    while last_end > second and digits[last_end - 1] == CLEAR[0]:
        last_end -= 1
    repeats, remainder = divmod(last_end - first - station_width, pitch)
    count = repeats + 1
    if count < min_stations or remainder:
        return None
    # Check a later station before allocating the packed comparison, so a
    # different pitch word can use the existing ordered scanner cheaply.
    middle = first + (count // 2) * pitch
    if not matches(digits, middle, station, end):
        return None

    # Each temporary has at most the decimal input precision, plus one pitch
    # for the geometric factor. Charge before opening the packed source.
    scratch.reserve(entries=8, nodes=4 * (end + pitch) + 128)
    offset = interior_begin
    scale = int(10 ** (end - offset))
    clear = (scale - 1) // 3
    head_delta = sum((digit - CLEAR[0]) * int(10**i) for i, digit in enumerate(word))
    station_delta = sum(
        (digit - CLEAR[0]) * int(10**i) for i, digit in enumerate(station)
    )
    power = int(10**pitch)
    series = (pow(power, count) - 1) // (power - 1)
    expected = (
        clear
        + head_delta * int(10 ** (begin - offset))
        + station_delta * series * int(10 ** (first - offset))
    )
    actual = (source // int(10**offset)) % scale
    return (pitch, count) if expected == actual else None

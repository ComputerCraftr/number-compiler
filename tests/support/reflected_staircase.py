"""Shared staircase sources and independent decimal row controls."""


def staircase_station_seed(
    multiplier: int, stations: int, *, pitches: tuple[int, ...] | None = None
) -> int:
    if multiplier == 2:
        start, station, gap, cap = "2433" + "3" * 346, "51666648", 250, "3371"
    else:
        start, station, gap, cap = "512966670" + "3" * 341, "84615", 254, "1"
    if stations >= 5:
        start += "3" * 256
    word = start + "9876543210" + "3" * 22
    pitch_word = pitches if pitches is not None else (len(station) + gap,)
    legs = tuple(station + "3" * (pitch - len(station)) for pitch in pitch_word)
    word += "".join(legs[i % len(legs)] for i in range(stations - 1))
    word += station + "3" * 80 + cap
    return int(word[::-1])


def literal_staircase_row(seed: int, multiplier: int, pairs: int) -> tuple[str, int]:
    origin = 0
    for _ in range(pairs):
        before = str(seed)
        following = multiplier * int(before[::-1])
        origin += len(before) + 1 - len(str(following))
        seed = multiplier * int(str(following)[::-1])
    return str(seed)[::-1], origin


def five_wake_twins() -> tuple[int, int]:
    """Physical sources differing only at low column 129."""
    source = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    twin = source[:129] + "2" + source[130:]
    return int(source[::-1]), int(twin[::-1])


def literal_five_row(seed: int, generation: int) -> str:
    for _ in range(generation):
        seed = 5 * int(str(seed)[::-1])
    return str(seed)[::-1]


def literal_five_band(
    seed: int, generation: int, start: int, count: int
) -> tuple[int, ...]:
    """Read a zero-extended band from the literal physical ×5 recurrence."""
    digits = literal_five_row(seed, generation)
    return tuple(
        int(digits[index]) if index < len(digits) else 0
        for index in range(start, start + count)
    )

"""Shared staircase sources and independent decimal row controls."""


def staircase_station_seed(multiplier: int, stations: int) -> int:
    if multiplier == 2:
        start, station, gap, cap = "2433" + "3" * 346, "51666648", 250, "3371"
    else:
        start, station, gap, cap = "512966670" + "3" * 341, "84615", 254, "1"
    if stations >= 5:
        start += "3" * 256
    word = start + "9876543210" + "3" * 22
    word += (station + "3" * gap) * (stations - 1) + station + "3" * 80 + cap
    return int(word[::-1])


def literal_staircase_row(seed: int, multiplier: int, pairs: int) -> tuple[str, int]:
    origin = 0
    for _ in range(pairs):
        before = str(seed)
        following = multiplier * int(before[::-1])
        origin += len(before) + 1 - len(str(following))
        seed = multiplier * int(str(following)[::-1])
    return str(seed)[::-1], origin

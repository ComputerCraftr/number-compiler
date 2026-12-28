"""Independent literal physical reference for five-reverse tests."""


def physical_widths(value: int, ticks: int) -> list[int]:
    widths = [len(str(value))]
    for _ in range(ticks):
        value = physical(value, 1)
        widths.append(len(str(value)))
    return widths


def physical(value: int, ticks: int) -> int:
    for _ in range(ticks):
        value = 5 * int(str(value)[::-1])
    return value


def mover_reissue_seed(*, good: bool = True) -> int:
    """One source needing a checked post-wake mover reissue."""
    low = (
        "512966670"
        + "3" * 25
        + "2970" * 17
        + ("33" if good else "34")
        + "2970" * 20
        + "2"
        + "1" * 25
    )
    high = "7" + "33516483" * 50
    return int((low + high[::-1])[::-1])

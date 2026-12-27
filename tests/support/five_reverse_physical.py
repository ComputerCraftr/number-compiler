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

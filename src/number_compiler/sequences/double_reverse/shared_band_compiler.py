"""Ordered shared-band compilation from issued physical boundary ports."""

from __future__ import annotations

from .dyadic_residue import two_tick_aperture
from .parent_relative_rails import relative_cell_with_carry

PERIOD = 3456
PARENT_WIDTH = 1139
CONTEXT = 22
TRAIN = 12
BAND = 11
PARENT_WORD_BYTES = 4 * PERIOD
SELECTOR_OFFSET = PARENT_WORD_BYTES
INITIAL_OFFSET = SELECTOR_OFFSET + PERIOD


def compile_shared_band(data: bytes, growth: tuple[int, ...]) -> bytes:
    """Compose two quiet-phase rails from checked parent and exterior bits."""
    parent = tuple(data[4 * i : 4 * i + 4] for i in range(PERIOD))
    selectors = data[SELECTOR_OFFSET:INITIAL_OFFSET]
    initial = (
        data[INITIAL_OFFSET : INITIAL_OFFSET + CONTEXT],
        data[INITIAL_OFFSET + CONTEXT : INITIAL_OFFSET + 2 * CONTEXT],
    )
    if (
        any(len(word) != 4 for word in parent)
        or len(selectors) != PERIOD
        or any(len(x) != CONTEXT for x in initial)
    ):
        raise ValueError("shared band parent is incomplete")
    rows: list[bytes | None] = [None] * PERIOD
    for rail in range(4):
        if growth[rail] != 0:
            continue
        if rail < 2:
            start = initial[rail][:TRAIN]
        else:
            prior = rail - 2
            candidates: set[bytes] = set()
            for exterior in range(10):
                result = two_tick_aperture(
                    parent[prior][-2:] + initial[prior] + bytes((exterior,)),
                    1 - growth[prior],
                    2 + CONTEXT,
                )
                if (
                    not (1 - growth[prior])
                    or result[1] == parent[(prior + 2) % PERIOD][-1]
                ):
                    candidates.add(result[2 : 2 + TRAIN])
            if len(candidates) != 1:
                raise ValueError("shared band initial rail splits at an inlet")
            start = candidates.pop()
        current = start
        for block in range(PERIOD // 4):
            phase = (rail + 4 * block) % PERIOD
            selector = selectors[phase]
            if selector not in (0, 1) or rows[phase] is not None:
                raise ValueError("shared band selector or phase is invalid")
            adjacent = parent[phase][-1:] + current
            bits = tuple(int(d >= 5) for d in current[1:]) + (selector,)
            midway = bytes(
                relative_cell_with_carry(adjacent[i], adjacent[i + 1], bits[i])
                for i in range(TRAIN)
            )
            middle = parent[(phase + 2) % PERIOD][-2:] + midway
            following = bytes(
                relative_cell_with_carry(middle[i], middle[i + 1], int(midway[i] >= 5))
                for i in range(TRAIN)
            )
            if rows[phase] is not None or rows[(phase + 2) % PERIOD] is not None:
                raise ValueError("shared band rails overlap")
            rows[phase] = current
            rows[(phase + 2) % PERIOD] = midway
            current = following
        if current != start:
            raise ValueError("shared band rail does not return to its source entry")
    if any(row is None for row in rows):
        raise ValueError("shared band omits a physical phase")
    complete = tuple(row for row in rows if row is not None)
    joined = tuple(parent[i][-1:] + complete[i] for i in range(PERIOD))
    for phase in range(PERIOD):
        next_phase = (phase + 1) % PERIOD
        twice_phase = (phase + 2) % PERIOD
        low, high, following = joined[phase], joined[next_phase], joined[twice_phase]
        bit = growth[phase % 4]
        for i in range(BAND):
            left, right = low[i + 1 - bit], low[i + 2 - bit]
            reflected = high[i + 1] // 2 + 5 * (high[i + 2] % 2)
            reflected_before = high[i] // 2 + 5 * (high[i + 1] % 2)
            next_reflected = following[i + 1] // 2 + 5 * (following[i + 2] % 2)
            if (2 * reflected + int(reflected_before >= 5)) % 10 != high[i + 1] or (
                2 * left + int(right >= 5)
            ) % 10 != next_reflected:
                raise ValueError("shared band lost an ordered physical port")
    return b"".join(joined)

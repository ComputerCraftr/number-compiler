"""Independent controls for the bounded native prime phase issuer."""

import math
from importlib import import_module


def trial_receipt(
    previous: int, ceiling: int, requested: int, limit: int
) -> tuple[list[tuple[int, int, int, int]], int, int, int, bool]:
    factors = [
        n
        for n in range(2, math.isqrt(ceiling) + 1)
        if all(n % p for p in range(2, math.isqrt(n) + 1))
    ]
    start = 3 if previous == 2 else previous + 2
    events: list[tuple[int, int, int, int]] = []
    seen = work = bit_work = 0
    current = previous
    for n in range(start, min(ceiling + 1, start + 2 * limit), 2):
        if n > current * current:
            break
        seen += 1
        work += 1
        bit_work += n.bit_length()
        composite = False
        for p in factors:
            if p == 2:
                continue
            if p * p > n:
                break
            work += 1
            bit_work += n.bit_length() + p.bit_length()
            if n % p == 0:
                composite = True
                break
        if composite:
            continue
        events.append((n, seen, work, bit_work))
        current = n
        seen = work = bit_work = 0
        if len(events) == requested:
            break
    examined = seen + sum(event[1] for event in events)
    complete = start + 2 * examined > ceiling and ceiling <= current * current
    return events, seen, work, bit_work, complete


def main() -> None:
    _prime_count = import_module("number_compiler.kernels._prime_count")

    for previous in (2, 3, 5, 7, 11, 97, 997, 65521):
        for requested, limit in ((1, 1), (1, 32), (8, 16), (64, 512)):
            ceiling = min(65536, previous + 700)
            assert _prime_count.phase_lane_batch(
                previous, ceiling, requested, limit
            ) == trial_receipt(previous, ceiling, requested, limit)
    bad = (
        (2, 65537, 1, 1),
        (2, 10, 65, 1),
        (2, 10, 1, 1025),
        (4, 10, 1, 1),
        (2, 10, 0, 1),
        (2, 10, 1, 0),
    )
    for args in bad:
        try:
            _prime_count.phase_lane_batch(*args)
        except ValueError:
            pass
        else:
            raise AssertionError(args)
    for invalid in ((True, 10, 1, 1), (2, 10.0, 1, 1)):
        try:
            _prime_count.phase_lane_batch(*invalid)
        except TypeError:
            pass
        else:
            raise AssertionError(invalid)
    try:
        _prime_count.phase_lane_batch(-1, 10, 1, 1)
    except OverflowError:
        pass
    else:
        raise AssertionError("negative source accepted")


if __name__ == "__main__":
    main()

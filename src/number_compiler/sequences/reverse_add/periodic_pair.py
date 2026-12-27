"""Bounded ordered carry faces for two periodic reverse-add steps."""

from fractions import Fraction
from math import gcd

from number_compiler.sequences.reverse_add.periodic_window import (
    WindowDecline,
    bounded_period,
    checked_source_sums,
    resolve_periodic_columns,
)


def checked_two_tick_periodic_band(
    source: Fraction, radix: int, start: int, count: int, max_bits: int
) -> tuple[int, ...] | None:
    """Project two ticks when both carry faces resolve in bounded lookahead.

    The first sum must stay strictly below one.  A radix-coprime q has
    period at most q−1, and the conservative bound covers both endpoints,
    original period folds and unreduced addition products.  Every unresolved
    face declines; no missing temporal period is reconstructed.
    """
    if (
        type(source) is not Fraction
        or not 0 < source < 1
        or not 2 <= radix <= 36
        or type(start) is not int
        or start < 1
        or type(count) is not int
        or not 1 <= count <= 4096
        or type(max_bits) is not int
    ):
        return None
    denominator = source.denominator
    if denominator > 2**31 - 1 or gcd(radix, denominator) != 1:
        return None
    lookahead = min(count, denominator - 1)
    period_bound = bounded_period(radix, denominator, lookahead)
    if (
        max_bits < 2 * period_bound * radix.bit_length() + denominator.bit_length() + 2
        or start - 1 > 2**63 - 1
    ):
        return None
    first = max(1, start - lookahead)
    last = start + count + 2 * lookahead - 1
    size = last - first + 1
    # One exact small-source column decides most first carries.  It is
    # independent of the native proposal and needs no periodic traversal.
    numerator = source.numerator
    inverse = pow(radix, -1, denominator)
    previous = numerator * inverse % denominator
    following_digit, remainder = divmod(radix * previous - numerator, denominator)
    if remainder or not 0 <= following_digit < radix:
        raise ValueError("reverse-add source seam differs")
    first_column = radix * numerator // denominator + following_digit
    if first_column > radix - 1:
        return None
    needs_prefix = first_column == radix - 1
    # With period at most two, reflection makes every sum equal to this
    # first column. An all-neutral source normalizes to the integer one.
    if needs_prefix and period_bound <= 2:
        one = checked_source_sums(source, radix, 1, 1)
        if one is None:
            return None
        if next(one) != first_column:
            raise ValueError("reverse-add source seam differs")
        # Reflection makes both columns neutral; the two-tick endpoint is 2.
        return (0,) * count
    if start == 1 and count == 1:
        next_remainder = radix * numerator % denominator
        previous_again = previous * inverse % denominator
        next_reverse, seam = divmod(radix * previous_again - previous, denominator)
        if seam:
            raise ValueError("reverse-add source seam differs")
        if radix * next_remainder // denominator + next_reverse == radix - 1:
            return None
    if size + (lookahead if needs_prefix and first > 1 else 0) > 4096:
        return None
    closed_cycle = (
        period_bound <= lookahead and pow(radix, period_bound, denominator) == 1
    )
    if closed_cycle:
        cycle_stream = checked_source_sums(source, radix, 1, period_bound)
        if cycle_stream is None:
            return None
        cycle = list(cycle_stream)
        if cycle[0] != first_column:
            raise ValueError("reverse-add source seam differs")
        for column in cycle:
            if column != radix - 1:
                if column >= radix:
                    return None
                break
        else:
            return (0,) * count
        columns = [
            cycle[(index - 1) % period_bound]
            for index in range(start - lookahead, last + 1)
        ]
    else:
        if needs_prefix and first > 1:
            prefix_stream = checked_source_sums(source, radix, 1, lookahead)
            if prefix_stream is None:
                return None
            for column in prefix_stream:
                if column != radix - 1:
                    if column >= radix:
                        return None
                    needs_prefix = False
                    break
            if needs_prefix:
                return (0,) * count if lookahead >= period_bound else None
        stream = checked_source_sums(source, radix, first, size)
        if stream is None:
            return None
        sums = list(stream)
        if needs_prefix:
            for column in sums[:lookahead]:
                if column != radix - 1:
                    if column >= radix:
                        return None
                    break
            else:
                return (0,) * count if lookahead >= period_bound else None

        # Reflect through the source seam: S_j = S_(1-j).
        columns = [
            sums[(index if index >= 1 else 1 - index) - first]
            for index in range(start - lookahead, last + 1)
        ]
    left: list[tuple[int, int] | None] = []
    nearest: tuple[int, int] | None = None
    for index, column in enumerate(columns):
        left.append(nearest)
        if column != radix - 1:
            nearest = (index, int(column >= radix))
    right: list[tuple[int, int] | None] = [None] * len(columns)
    nearest = None
    for index in range(len(columns) - 1, -1, -1):
        right[index] = nearest
        if columns[index] != radix - 1:
            nearest = (index, int(columns[index] >= radix))

    second_columns: list[int] = []
    for index in range(lookahead, lookahead + count + lookahead):
        before, after = left[index], right[index]
        if (
            before is None
            or after is None
            or index - before[0] > lookahead
            or after[0] - index > lookahead
        ):
            return None
        second_columns.append(
            (columns[index] + before[1]) % radix + (columns[index] + after[1]) % radix
        )
    result = resolve_periodic_columns(
        second_columns, radix, count, lookahead, period_bound
    )
    return None if result is WindowDecline.UNRESOLVED else result

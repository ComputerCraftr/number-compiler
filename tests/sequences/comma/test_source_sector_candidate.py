"""Check candidate sector formulas against an independent literal walk."""

import pytest

from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    NearSector,
    sector_duration_and_cut,
)


def _increments(leading: int, digit: int, count: int) -> tuple[int, ...]:
    values = [0]
    for _ in range(count):
        values.append(values[-1] + 10 * digit + leading)
        digit = (digit + leading) % 10
    return tuple(values)


def _fixture(
    leading: int, offset: int, exponent: int
) -> tuple[EntrySector, NearSector]:
    # Generate untrusted finite primitives independently, by literal phase steps.
    digit = offset % 10
    length = next(i for i in range(1, 11) if i * leading % 10 == 0)
    period_values = _increments(leading, digit, length)
    period = period_values[-1]
    extra = int(leading < 9)
    headroom = 1 + extra + ((pow(10, exponent, period) - offset - 1 - extra) % period)
    germ_digit = (-headroom) % 10
    germ = [0]
    while True:
        next_value = germ[-1] + 10 * germ_digit + leading
        if next_value > headroom - extra - 1:
            break
        germ.append(next_value)
        germ_digit = (germ_digit + leading) % 10
    entry = EntrySector(
        leading,
        0,
        offset,
        exponent % 924,
        headroom,
        period,
        length,
        len(germ) - 1,
        period_values[:-1],
        tuple(germ),
    )
    near = NearSector(leading, 0, headroom, len(germ) - 1, tuple(germ))
    return entry, near


@pytest.mark.parametrize("leading,offset", [(1, 0), (2, 19), (7, 0), (9, 59)])
def test_formulas_follow_literal_sector_walk(leading: int, offset: int) -> None:
    exponent = 5
    entry, near = _fixture(leading, offset, exponent)
    duration, start = sector_duration_and_cut(
        entry, exponent, 0, charge_work=lambda _: None, charge_bits=lambda _: None
    )
    value = start
    for cut in range(duration + 1):
        if cut in {0, 1, duration // 2, duration - 1, duration}:
            assert sector_duration_and_cut(
                entry,
                exponent,
                cut,
                charge_work=lambda _: None,
                charge_bits=lambda _: None,
            ) == (duration, value)
        value += 10 * (value % 10) + leading
    near_duration, near_start = sector_duration_and_cut(
        near, exponent, 0, charge_work=lambda _: None, charge_bits=lambda _: None
    )
    value = near_start
    for cut in range(near_duration + 1):
        assert sector_duration_and_cut(
            near, exponent, cut, charge_work=lambda _: None, charge_bits=lambda _: None
        ) == (near_duration, value)
        value += 10 * (value % 10) + leading
    with pytest.raises(ValueError, match="cut exceeds"):
        sector_duration_and_cut(
            near,
            exponent,
            near_duration + 1,
            charge_work=lambda _: None,
            charge_bits=lambda _: None,
        )


def test_candidate_tables_require_exact_naturals_and_shape() -> None:
    with pytest.raises(ValueError):
        NearSector(1, 0, 20, 1, (0, True))
    with pytest.raises(ValueError):
        NearSector(1, 0, 20, 1, (0,))
    entry, _ = _fixture(1, 0, 5)
    with pytest.raises(ValueError, match="phase"):
        sector_duration_and_cut(
            entry, 6, 0, charge_work=lambda _: None, charge_bits=lambda _: None
        )


@pytest.mark.parametrize(
    "leading,offset,exponent,headroom,period,length,germ",
    [(1, 3, 5, 177, 460, 10, 3), (2, 91, 10, 29, 260, 5, 1)],
)
def test_source_export_prototypes(
    leading: int,
    offset: int,
    exponent: int,
    headroom: int,
    period: int,
    length: int,
    germ: int,
) -> None:
    entry, _ = _fixture(leading, offset, exponent)
    assert (entry.headroom, entry.period, entry.cycle_length, entry.germ_duration) == (
        headroom,
        period,
        length,
        germ,
    )
    value = leading * 10**exponent + offset
    for cut in range(15):
        _, point = sector_duration_and_cut(
            entry, exponent, cut, charge_work=lambda _: None, charge_bits=lambda _: None
        )
        assert point == value
        value += 10 * (value % 10) + leading

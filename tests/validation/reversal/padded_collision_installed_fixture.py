"""Exercise the installed band owner over a long physical approach."""

from __future__ import annotations

import json
import sys
from contextlib import ExitStack
from importlib.util import find_spec
from pathlib import Path
from time import perf_counter
from typing import Never
from unittest.mock import patch

from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from number_compiler.sequences.five_reverse.source_adapter import (
    FiveReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def forbidden(*args: object, **kwargs: object) -> Never:
    raise AssertionError("a protected band dispatched a child, row, or native action")


def append_background(prefix: int, count: int) -> int:
    power: int = 10**count
    return prefix * power + (power - 1) // 3


def short_literal() -> tuple[int, ...]:
    # Remove the approach and leave the same two isolated contacts, with
    # enough physical background to run both under ordinary integer reversal.
    inlet = (
        "2433"
        + "3" * 396
        + "0792"
        + "51666648"
        + "3" * 250
        + "51666648"
        + "3" * 250
        + "3371"
    )
    value = int(inlet[::-1])
    for _ in range(284):
        value = 2 * int(str(value)[::-1])
    start = 400 + 4 + 258 - 71
    return tuple(map(int, str(value)[::-1][start : start + 18]))


def five_literal() -> tuple[tuple[int, ...], tuple[int, ...]]:
    # Remove the free approach, preserving both physical stations. Independently
    # recover the units displacement from literal one-step odd widths.
    mover = 520
    inlet = (
        "512966670"
        + "3" * (mover - 9)
        + "2970"
        + "84615"
        + "3" * 254
        + "84615"
        + "3" * 250
        + "1"
    )
    value = int(inlet[::-1])
    shifts: list[int] = []
    for _ in range(142):
        odd = 5 * int(str(value)[::-1])
        shifts.append(len(str(value)) + 1 - len(str(odd)))
        value = 5 * int(str(odd)[::-1])
    pattern = tuple(shifts[:6])
    assert all(shift == pattern[pair % 6] for pair, shift in enumerate(shifts))
    start = mover + 4 + 259 - 2 - sum(shifts)
    return tuple(map(int, str(value)[::-1][start : start + 26])), pattern


def five_case() -> tuple[FiveReverseTermQuery, int, tuple[int, ...]]:
    expected, trim = five_literal()
    mover, approach = 340_009, 250_000
    ticks = 4 * (approach + 71)
    seed = int("1" + "3" * 250 + "51648" + "3" * 254 + "51648")
    seed = append_background(seed, 4 * approach) * 10_000 + 792
    seed = append_background(seed, mover - 9) * 10**9 + 76_669_215
    cycles, tail = divmod(ticks // 2, len(trim))
    origin = cycles * sum(trim) + sum(trim[:tail])
    start = mover + 4 + 4 * approach + 259 - 2 - origin
    return (
        FiveReverseTermQuery(
            ticks, seed=seed, max_steps=ticks, max_state_bits=8_000_000
        ),
        start,
        expected,
    )


def double_case() -> tuple[DoubleReverseTermQuery, int, tuple[int, ...]]:
    expected = short_literal()
    assert expected == tuple(map(int, "514851485148330792"))
    mover, approach = 40, 250_000
    blocks = approach + 71
    ticks = 4 * blocks
    seed = int("1733" + "3" * 50 + "84666615" + "3" * 250 + "84666615")
    seed = append_background(seed, 4 * approach)
    seed = seed * 10_000 + 2970
    seed = append_background(seed, mover - 4) * 10_000 + 3342
    start = mover + 4 + 4 * approach + 258 - blocks
    return (
        DoubleReverseTermQuery(
            ticks, seed=seed, max_steps=ticks, max_state_bits=6_000_000
        ),
        start,
        expected,
    )


def front_source(multiplier: int, begin: int, extra: int, *, first: bool) -> int:
    # Build the units-first word without converting a million-digit decimal
    # literal. The two source stations are separated by an even number of threes.
    station = "51666648" if multiplier == 2 else "84615"
    gap = 250 if multiplier == 2 else 254
    high = "1733" if multiplier == 2 else "1"
    value = int(high + "3" * 50 + station[::-1])
    value = append_background(value, gap + 2 * extra)
    middle = station[::-1] if first else "3" * len(station)
    value = value * 10 ** len(station) + int(middle)
    value = append_background(value, 22)
    value = value * 10**10 + 1_234_567_89
    if multiplier == 2:
        return append_background(value, begin - 4) * 10_000 + 3342
    return append_background(value, begin - 9) * 10**9 + 76_669_215


def front_literal(
    multiplier: int, *, first: bool
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    value = front_source(multiplier, 400, 0, first=first)
    trims: list[int] = []
    for _ in range(143):
        before = str(value)
        odd = multiplier * int(before[::-1])
        if multiplier == 5:
            trims.append(len(before) + 1 - len(str(odd)))
        value = multiplier * int(str(odd)[::-1])
    if multiplier == 2:
        origin = (143 + 1) // 2
        raw_station = 400 + 290
    else:
        pattern = tuple(trims[:6])
        assert all(shift == pattern[index % 6] for index, shift in enumerate(trims))
        origin = sum(trims)
        raw_station = 400 + 291
    result = str(value)[::-1]
    return tuple(
        map(int, result[raw_station - origin : raw_station - origin + 12])
    ), tuple(trims[:6])


def front_case(
    multiplier: int,
) -> tuple[DoubleReverseTermQuery | FiveReverseTermQuery, int, tuple[int, ...]]:
    expected, pattern = front_literal(multiplier, first=True)
    no_first, _ = front_literal(multiplier, first=False)
    if multiplier == 2:
        assert expected == tuple(map(int, "116666483333"))
        assert no_first == tuple(map(int, "139766483333"))
    else:
        assert expected == tuple(map(int, "226153333333"))
        assert no_first == tuple(map(int, "374253333333"))

    # The guarded gap transfer fixes the ten-digit front before reaching the
    # second station. Its input sees the same parity-aligned stationary gap as
    # the literal fixture, with one million extra physical ticks.
    extra = 500_000
    begin = 40 if multiplier == 2 else 340_000
    pairs = 143 + extra
    ticks = 2 * pairs
    seed = front_source(multiplier, begin, extra, first=True)
    query: DoubleReverseTermQuery | FiveReverseTermQuery
    if multiplier == 2:
        raw = begin + 290 + 2 * extra
        start = raw - (pairs + 1) // 2
        query = DoubleReverseTermQuery(
            ticks, seed=seed, max_steps=ticks, max_state_bits=8_000_000
        )
    else:
        cycles, tail = divmod(pairs, len(pattern))
        origin = cycles * sum(pattern) + sum(pattern[:tail])
        raw = begin + 291 + 2 * extra
        start = raw - origin
        query = FiveReverseTermQuery(
            ticks, seed=seed, max_steps=ticks, max_state_bits=8_000_000
        )
    return query, start, expected


def block_dense_paths(stack: ExitStack, five: bool) -> None:
    blocked: tuple[tuple[type, str], ...]
    if five:
        blocked = (
            (FiveReverseTerm, "_endpoint_value"),
            (FiveReverseTerm, "packed_value"),
            (FiveReverseTerm, "_next"),
            (FiveReverseSourceAdapter, "apply_steps"),
        )
        native = (
            "number_compiler.arithmetic.carry.native_reverse_actions.diagonal_endpoint"
        )
    else:
        blocked = (
            (DoubleReverseTerm, "prepare_endpoint"),
            (DoubleReverseTemporalHashlife, "pointed_window"),
            (DoubleReverseTemporalHashlife, "_cone_step"),
            (DoubleReverseSourceAdapter, "_apply_word"),
        )
        native = "number_compiler.sequences.double_reverse.source_adapter.try_native_root_endpoint"
    for owner, method in blocked:
        stack.enter_context(patch.object(owner, method, forbidden))
    stack.enter_context(patch(native, forbidden))


def main() -> None:
    package = find_spec("number_compiler")
    assert package is not None and package.origin is not None
    assert Path(package.origin).resolve().is_relative_to(Path(sys.prefix).resolve())
    extension = find_spec("number_compiler.kernels._reflected_multiply")
    assert (extension is not None) == (sys.argv[1] == "native")
    if extension is not None:
        assert extension.origin is not None
        assert (
            Path(extension.origin).resolve().is_relative_to(Path(sys.prefix).resolve())
        )
    choice = sys.argv[2] if len(sys.argv) > 2 else "double"
    front = choice.startswith("front-")
    five = choice in ("five", "front-five")
    clock = perf_counter()
    query, start, expected = (
        front_case(5 if five else 2)
        if front
        else five_case()
        if five
        else double_case()
    )
    compiler = NumberCompiler(shared_cache=False)
    setup = perf_counter() - clock
    try:
        with ExitStack() as stack:
            block_dense_paths(stack, five)
            clock = perf_counter()
            term = compiler.project(query)
            projection = perf_counter() - clock
            before = term.execution_metrics()
            assert before is not None
            clock = perf_counter()
            assert term.read_digit_band(start, len(expected)) == expected
            cold = perf_counter() - clock
            acquired = term.execution_metrics()
            assert acquired is not None
            clock = perf_counter()
            assert term.read_digit_band(start + 1, len(expected) - 1) == expected[1:]
            warm = perf_counter() - clock
            after = term.execution_metrics()
            assert after is not None
            checked = dict(acquired.construction.reflected_strip_work or ())
            work = dict(after.construction.reflected_strip_work or ())
            if front:
                assert work["front_admissions"] == 1
                assert work["front_band_hits"] == 2
                assert work["front_fixed_returns"] >= 2
                assert work["front_fixed_returns"] == checked["front_fixed_returns"]
                assert work["front_source_digits"] == checked["front_source_digits"]
                assert (
                    0 <= work["front_local_cells"] - checked["front_local_cells"] <= 50
                )
            else:
                assert work["contact_admissions"] == 1
                assert work["contact_band_hits"] == 2
                assert work["contact_local_cells"] == checked["contact_local_cells"]
                if five:
                    assert (
                        work["contact_packed_digits"]
                        == work["contact_source_digits"] + 1
                    )
                else:
                    issued = dict(before.construction.reflected_strip_work or ())
                    assert (
                        checked["contact_local_cells"] == issued["contact_local_cells"]
                    )
            assert not after.construction.native_reverse_work
            assert not after.construction.five_reverse_work
            print(
                json.dumps(
                    {
                        "ticks": query.index,
                        "digits": "".join(map(str, expected)),
                        "setup_seconds": setup,
                        "project_seconds": projection,
                        "cold_band_seconds": cold,
                        "warm_band_seconds": warm,
                        "work": work,
                    }
                )
            )
    finally:
        compiler.clear_powered_cache()


if __name__ == "__main__":
    main()

"""Verify installed octal XOR source reads with physical execution forbidden."""

import sys
from pathlib import Path
from typing import Never
from unittest.mock import patch

import number_compiler
from number_compiler import NumberCompiler, Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.sequences.xor_rev8.term import XorRev8Term


def forbid(*args: object, **kwargs: object) -> Never:
    raise AssertionError("a source-issued band constructed an endpoint")


def _linear_apply(columns: tuple[int, ...], value: int) -> int:
    result = 0
    while value:
        bit = value & -value
        result ^= columns[bit.bit_length() - 1]
        value ^= bit
    return result


def _literal_anchored_low_band(index: int) -> tuple[int, ...]:
    # Independent powering of the four-row recurrence modulo eight octal
    # digits. Shift operators cannot bring any discarded high bits back.
    bits = 24
    mask = (1 << bits) - 1
    anchor = 1
    initial = 0
    for tick in range(1, 6):
        anchor ^= 2 * int(format(anchor, "o")[::-1], 8)
        if tick >= 2:
            initial |= anchor << (bits * (tick - 2))

    def step(state: int) -> int:
        a = state & mask
        b = (state >> bits) & mask
        c = (state >> (2 * bits)) & mask
        following = c ^ (c << 3) ^ (c << 6) ^ (b << 3) ^ (b << 6) ^ (a << 6)
        return (state >> bits) | ((following & mask) << (3 * bits))

    power = tuple(step(1 << i) for i in range(4 * bits))
    steps = index - 2
    while steps:
        if steps & 1:
            initial = _linear_apply(power, initial)
        steps >>= 1
        if steps:
            power = tuple(_linear_apply(power, column) for column in power)
    return tuple((initial >> (3 * i)) & 7 for i in range(8))


def _check_contact(
    compiler: NumberCompiler, stations: tuple[int, ...], *, compact: bool = False
) -> None:
    width, ticks = 640, 109
    scanned = stations[-1] + 1
    seed = (1 << (3 * (width - 1))) | (6 << (3 * (width - 9)))
    for station in stations:
        seed |= 1 << (3 * (width - 1 - station))
    value = seed
    for _ in range(ticks):
        value ^= 3 * int(format(value, "o")[::-1], 8)
    digits = tuple(map(int, format(value, "o")[::-1]))
    term = compiler.project(Xor3Rev8TermQuery(ticks, seed=seed, max_fallback_steps=0))
    assert term.read_digit_band(105, 16) == digits[105:121]
    before = term.execution_metrics()
    assert before is not None
    first = dict(before.construction.xor_rev8_work or ())
    assert term.read_digit_band(len(digits) - 120, 16) == digits[-120:-104]
    after = term.execution_metrics()
    assert after is not None
    warm = dict(after.construction.xor_rev8_work or ())
    assert warm["contact_source_digits"] == first["contact_source_digits"] == scanned
    if compact:
        nodes = after.resources.nodes
        assert nodes is not None and nodes < len(stations)
    assert warm["contact_band_digits"] == first["contact_band_digits"] + 16
    assert (
        not {
            "literal_steps",
            "literal_endpoints",
            "spatial_physical_rows",
            "contact_endpoints",
        }
        & warm.keys()
    )


def main() -> None:
    assert number_compiler.__file__ is not None
    assert (
        Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    )
    compiler = NumberCompiler(shared_cache=False)
    index = 10**100
    with (
        patch.object(XorRev8Term, "_literal", forbid),
        patch.object(XorRev8Term, "materialize", forbid),
    ):
        two = compiler.project(Xor2Rev8TermQuery(index, seed=3, max_fallback_steps=0))
        three = compiler.project(Xor3Rev8TermQuery(index, seed=1, max_fallback_steps=0))
        assert two.read_digit_band(index - 1, 4) == (1, 0, 0, 0)
        assert two.digit(0) == 7
        assert two.read_digit_band(0, 8) == _literal_anchored_low_band(index + 1)
        assert three.read_digit_band(0, 4) == (3, 0, 0, 0)
        assert three.read_digit_band((index - 1) // 2, 3) == (1, 0, 0)
        _check_contact(compiler, (19, 53, 91, 111))
        _check_contact(compiler, tuple(range(19, 112, 7)), compact=True)
        for term in (two, three):
            metrics = term.execution_metrics()
            assert metrics is not None
            work = dict(metrics.construction.xor_rev8_work or ())
            assert work
            assert (
                not {
                    "literal_steps",
                    "literal_endpoints",
                    "cartier_endpoints",
                    "translation_value_builds",
                }
                & work.keys()
            )


if __name__ == "__main__":
    main()

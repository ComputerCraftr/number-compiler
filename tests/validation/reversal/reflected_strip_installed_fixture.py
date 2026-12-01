"""Check installed physical digit and band demands against a literal orbit."""

import json
import sys
from importlib.util import find_spec
from unittest.mock import patch

from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def expected_band(
    source: str, multiplier: int, ticks: int, start: int
) -> tuple[int, ...]:
    value = int(source)
    for _ in range(ticks):
        value = multiplier * int(str(value)[::-1])
    return tuple(int(digit) for digit in str(value)[::-1][start : start + 32])


def forbidden(*args: object, **kwargs: object) -> int:
    raise AssertionError("a certified band tried to construct a physical row")


def check() -> None:
    mode = sys.argv[1]
    extension = find_spec("number_compiler.kernels._reflected_multiply")
    assert (extension is not None) == (mode == "native")

    tiles = ("029703297", "029702967")
    two = "17" + "".join(tiles[index.bit_count() % 2] for index in range(160)) + "42"
    five = "1786921587" + "079207923" + 1600 * "6" + "0769207923" + "10"
    compiler = NumberCompiler(shared_cache=False)
    output = {}
    for multiplier, source, start, query_type, owner, blocked in (
        (
            2,
            two,
            800,
            DoubleReverseTermQuery,
            DoubleReverseSourceAdapter,
            "_apply_word",
        ),
        (5, five, 812, FiveReverseTermQuery, FiveReverseTerm, "_endpoint_value"),
    ):
        query = query_type(512, seed=int(source), max_state_bits=20000)
        literal = expected_band(source, multiplier, query.index, start)
        with patch.object(owner, blocked, forbidden):
            term = compiler.project(query)
            assert term.read_digit_band(start, 32) == literal
            assert term.read_digit_band(start + 1, 5) == literal[1:6]
            assert term.digit(start + 1) == literal[1]
            metrics = term.execution_metrics()
            assert metrics is not None
            construction = metrics.construction
            work = dict(construction.reflected_strip_work or ())
            assert work["guard_admissions"] == 1
            assert work["band_hits"] == 2 and work["band_digits"] == 37
            assert work["digit_hits"] == 1
            assert not construction.native_reverse_work
            output[str(multiplier)] = "".join(map(str, literal))
    print(json.dumps(output))


if __name__ == "__main__":
    check()

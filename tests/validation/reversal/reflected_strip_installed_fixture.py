"""Check installed physical digit and band demands against a literal orbit."""

import json
import sys
from importlib.util import find_spec
from unittest.mock import patch

from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.api.reverse_payloads import (
    DoubleReverseTermPayload,
    FiveReverseTermPayload,
)
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def expected_band(
    source: str, multiplier: int, ticks: int, start: int
) -> tuple[int, ...]:
    value = expected_endpoint(source, multiplier, ticks)
    return tuple(int(digit) for digit in str(value)[::-1][start : start + 32])


def expected_endpoint(source: str, multiplier: int, ticks: int) -> int:
    value = int(source)
    for _ in range(ticks):
        value = multiplier * int(str(value)[::-1])
    return value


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


def check_whole_endpoint() -> None:
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )

    source = "17" + "029703297" * 230 + "88"
    compiler = NumberCompiler(shared_cache=False)
    projected = compiler.project(
        DoubleReverseTermQuery(512, seed=int(source), max_state_bits=8192)
    )
    payload = projected.payload
    assert isinstance(payload, DoubleReverseTermPayload)
    owner = payload.term
    original: object = vars(DoubleReverseTemporalHashlife)["_cone_step"]
    assert callable(original)
    try:
        with (
            patch(
                "number_compiler.sequences.double_reverse.source_adapter.try_native_root_endpoint",
                side_effect=AssertionError("native root preceded the source guard"),
            ),
            patch(
                "number_compiler.sequences.double_reverse.temporal_carry_spacetime.try_native_reflected_endpoint",
                side_effect=AssertionError(
                    "native whole operand preceded the source guard"
                ),
            ),
            patch.object(
                DoubleReverseTemporalHashlife,
                "_cone_step",
                autospec=True,
                side_effect=original,
            ) as fringe,
        ):
            assert projected.materialize(max_bits=8192) == expected_endpoint(
                source, 2, 512
            )
        counts = owner.metrics()
        hits = counts["double_reverse_translated_whole_tile_hits"]
        assert hits == 2
        assert (
            fringe.call_count
            == counts["double_reverse_hashlife_tile_selections"] - hits
        )
    finally:
        owner.dispose()

    missed = compiler.project(DoubleReverseTermQuery(2048, seed=196))
    missed_payload = missed.payload
    assert isinstance(missed_payload, DoubleReverseTermPayload)
    try:
        assert missed.materialize(max_bits=4096) == expected_endpoint("196", 2, 2048)
    finally:
        missed_payload.term.dispose()

    raw = "70" + "6" * 794 + "1400"
    five = compiler.project(FiveReverseTermQuery(32, seed=int(raw)))
    five_payload = five.payload
    assert isinstance(five_payload, FiveReverseTermPayload)
    try:
        with (
            patch.object(FiveReverseTerm, "packed_value", forbidden),
            patch.object(FiveReverseTerm, "_next", forbidden),
        ):
            exact = expected_endpoint(raw, 5, 32)
            assert five.materialize(max_bits=4096) == exact
            for position in (60, 121, 511):
                assert five.read_digit_band(position, 32) == tuple(
                    int(digit) for digit in str(exact)[::-1][position : position + 32]
                )
        work = five_payload.term.resource_ledger.counters
        assert work["five_reverse_uniform_band_actions"] == 1
        assert work["five_reverse_uniform_band_symbols"] == 762
        assert work.get("native_diagonal_tiles", 0) == 0
    finally:
        five_payload.term.dispose()


if __name__ == "__main__":
    if sys.argv[2:] == ["whole"]:
        check_whole_endpoint()
    else:
        check()

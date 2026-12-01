"""Physical digit-band demands use the admitted decimal source owner."""

from __future__ import annotations

import pytest

from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def _literal_band(
    seed: int, multiplier: int, ticks: int, start: int, count: int
) -> tuple[int, ...]:
    word = str(reverse_multiply_literal(seed, ticks, multiplier))
    return tuple(int(digit) for digit in word[::-1][start : start + count])


def _work(
    compiler: NumberCompiler, query: DoubleReverseTermQuery | FiveReverseTermQuery
) -> dict[str, int]:
    metrics = compiler.project(query).execution_metrics()
    assert metrics is not None
    return dict(metrics.construction.reflected_strip_work or ())


def test_nonperiodic_2rev10_band_uses_the_ordered_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    tiles = ("029703297", "029702967")
    word = "17" + "".join(tiles[index.bit_count() % 2] for index in range(160)) + "42"
    assert all(
        word[2 : 2 + period] != word[2 + period : 2 + 2 * period]
        or any(word[i] != word[i - period] for i in range(2 + period, len(word) - 2))
        for period in (9, 18, 36, 72)
    )
    query = DoubleReverseTermQuery(512, seed=int(word), max_state_bits=10000)
    compiler = NumberCompiler(shared_cache=False)
    projected = compiler.project(query)
    start = 800
    expected = _literal_band(query.seed, 2, query.index, start, 32)

    def forbidden(*args: object, **kwargs: object) -> int:
        pytest.fail("translating band entered the temporal row executor")

    monkeypatch.setattr(DoubleReverseSourceAdapter, "_apply_word", forbidden)
    assert projected.read_digit_band(start, 32) == expected
    assert projected.read_digit_band(start + 1, 7) == expected[1:8]
    work = _work(compiler, query)
    assert work["guard_admissions"] == 1
    assert work["band_hits"] == 2 and work["band_digits"] == 39


@pytest.mark.parametrize("last", ("57", "10"))
def test_5rev10_band_proves_all_physical_alignments(
    last: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    flank = "07692079230769207692"
    word = "1786921587" + flank + "6" * 820 + flank[::-1] + last
    query = FiveReverseTermQuery(128, seed=int(word), max_state_bits=10000)
    compiler = NumberCompiler(shared_cache=False)
    projected = compiler.project(query)
    start = len(word) // 2
    expected = _literal_band(query.seed, 5, query.index, start, 32)

    def forbidden(*args: object, **kwargs: object) -> int:
        pytest.fail("aligned plateau attempted to build an endpoint")

    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", forbidden)
    assert projected.read_digit_band(start, 32) == expected
    assert projected.digit(start) == expected[0]
    work = _work(compiler, query)
    assert work == {
        "guard_source_digits": len(word),
        "guard_admissions": 1,
        "band_hits": 1,
        "band_digits": 32,
        "digit_hits": 1,
    }


@pytest.mark.parametrize(("last", "mutate"), (("00", False), ("57", True)))
def test_5rev10_plateau_refusals_keep_exact_output(last: str, mutate: bool) -> None:
    word = "1786921587" + "3" * 614 + last
    if mutate:
        middle = len(word) // 2
        word = word[:middle] + "7" + word[middle + 1 :]
    query = FiveReverseTermQuery(128, seed=int(word), max_state_bits=10000)
    compiler = NumberCompiler(shared_cache=False)
    projected = compiler.project(query)
    start = len(word) // 2
    assert projected.read_digit_band(start, 16) == _literal_band(
        query.seed, 5, query.index, start, 16
    )
    work = _work(compiler, query)
    assert "band_hits" not in work and "guard_admissions" not in work

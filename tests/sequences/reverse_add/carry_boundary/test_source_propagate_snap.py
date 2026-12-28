"""Source-bound compressed propagate snap controls."""

import pytest

from number_compiler.sequences.reverse_add.carry_boundary.temporal_port_quotient import (
    SymmetricCoefficientPort,
)


def _expand(runs: tuple[tuple[int, int], ...]) -> tuple[int, ...]:
    return tuple(value for value, count in runs for _ in range(count))


@pytest.mark.parametrize(
    ("digits", "start", "expected_birth"),
    [
        ((1, 1, 1, 1, 6, 8, 8, 1), 1, 0),
        ((2, 3, 2, 4, 1, 2, 4, 1, 5, 7, 8, 7), 2, 1),
    ],
)
def test_source_snap_uses_checked_carry_and_width(
    digits: tuple[int, ...], start: int, expected_birth: int
) -> None:
    source = SymmetricCoefficientPort.from_source_digits(digits)
    bound = 5 * len(source.half_runs)
    readout = source.propagate_snap(start, max_work=bound)
    assert readout.snap is not None
    first, stop, pair_sum, maximal = readout.snap
    successor = source.successor_with_carry()
    assert successor.carry.growth == expected_birth
    assert readout.source_width == source.width
    assert (
        readout.target_width == successor.target.width == source.width + expected_birth
    )
    assert 0 < readout.work_used <= bound
    target = _expand(successor.target.full_runs())
    assert target[first:stop] == (pair_sum,) * (stop - first)
    if maximal:
        assert target[first - 1] != pair_sum
        assert target[stop] != pair_sum


def test_budget_rejected_before_source_normalization(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = SymmetricCoefficientPort.from_source_digits((1, 1, 1, 1, 6, 8, 8, 1))

    def fail(_source: SymmetricCoefficientPort) -> None:
        pytest.fail("underfunded request entered normalization")

    monkeypatch.setattr(SymmetricCoefficientPort, "normalize_with_carry", fail)
    with pytest.raises(ValueError, match="work cap"):
        source.propagate_snap(1, max_work=5 * len(source.half_runs) - 1)


def test_2171_and_nonboundary_miss_keep_their_source_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = SymmetricCoefficientPort.from_source_digits((1, 7, 1, 2))

    def fail(_source: SymmetricCoefficientPort) -> None:
        pytest.fail("nonmatching run entered normalization")

    monkeypatch.setattr(SymmetricCoefficientPort, "normalize_with_carry", fail)
    result = source.propagate_snap(1, max_work=5 * len(source.half_runs))
    assert result.source_width == 4
    assert result.snap is None and result.target_width is None
    assert result.work_used == 2


def test_zero_overlap_has_checked_width_and_paid_work() -> None:
    digits = (2, 3, 9, 0, 6, 0, 9, 8)
    source = SymmetricCoefficientPort.from_source_digits(digits)
    result = source.propagate_snap(2, max_work=5 * len(source.half_runs))
    assert result.snap is None
    assert result.target_width == source.width + 1
    assert result.work_used > 0


def test_failed_normalization_debits_reserved_source_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = SymmetricCoefficientPort.from_source_digits((1, 1, 1, 1, 6, 8, 8, 1))

    def refuse(_source: SymmetricCoefficientPort) -> None:
        raise ValueError("noncanonical physical target")

    monkeypatch.setattr(SymmetricCoefficientPort, "normalize_with_carry", refuse)
    bound = 5 * len(source.half_runs)
    result = source.propagate_snap(1, max_work=bound)
    assert result.refusal == "normalization"
    assert result.snap is None and result.target_width is None
    assert result.work_used == bound

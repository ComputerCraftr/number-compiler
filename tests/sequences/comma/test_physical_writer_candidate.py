"""Independent literal spot checks for the untrusted physical writer."""

from collections.abc import Callable
from hashlib import sha256
from pathlib import Path
from typing import Literal, cast

import pytest

from number_compiler.sequences.comma import physical_writer_candidate as writer
from number_compiler.sequences.comma.boundary_chart import BoundaryChart
from number_compiler.sequences.comma.physical_writer_candidate import (
    physical_first_stop,
    source20_first_stop,
)
from number_compiler.sequences.comma.source_sector_candidate import PhysicalFragment
from tests.support.private_attributes import private_test_attribute


def _children(value: int) -> list[int]:
    children: list[int] = []
    for leading in range(1, 10):
        child = value + 10 * (value % 10) + leading
        if int(str(child)[0]) == leading:
            children.append(child)
    return children


def test_n2_phase_ten_first_fork() -> None:
    result = physical_first_stop("N", 2, 10)
    assert (result.source, result.duration, result.terminal) == (
        19999999999,
        143298005692,
        6999999999963,
    )
    assert (result.fork_digit, result.exponent, result.elapsed_decades) == (7, 12, 2)
    assert result.at(result.duration) == result.terminal
    assert _children(result.terminal) == [6999999999999, 7000000000000]


@pytest.mark.parametrize("kind", ["N", "Z"])
@pytest.mark.parametrize("digit", range(2, 10))
def test_bounded_literal_cuts(kind: Literal["N", "Z"], digit: int) -> None:
    result = physical_first_stop(kind, digit, 5)
    value = result.source
    for offset in range(min(60, result.duration)):
        assert result.at(offset) == value
        (value,) = _children(value)
    assert result.at(min(60, result.duration)) == value
    for fragment in result.iter_fragments():
        for offset in {0, fragment.steps // 2, fragment.steps - 1}:
            assert _children(fragment.at(offset)) == [fragment.at(offset + 1)]
    children = _children(result.terminal)
    assert len(children) == (0 if result.fork_digit is None else 2)


def test_exponent_admission_and_cut_bounds() -> None:
    with pytest.raises(ValueError, match="at least five"):
        physical_first_stop("N", 2, 4)
    result = physical_first_stop("N", 2, 5)
    for offset in (-1, result.duration + 1):
        with pytest.raises(ValueError, match="outside"):
            result.at(offset)


def test_weighted_cuts_at_every_fragment_boundary() -> None:
    result = physical_first_stop("N", 2, 10)
    offset = 0
    for fragment in result.iter_fragments():
        assert result.at(offset) == fragment.source
        offset += fragment.steps
        assert result.at(offset) == fragment.at(fragment.steps)
    assert offset == result.duration


def test_callbacks_charge_and_stop_before_large_power() -> None:
    class FalsyCharge:
        def __init__(self) -> None:
            self.amounts: list[int] = []

        def __bool__(self) -> bool:
            return False

        def __call__(self, amount: int) -> None:
            self.amounts.append(amount)

    work = FalsyCharge()
    bits = FalsyCharge()
    result = physical_first_stop("N", 2, 5, charge_work=work, charge_bits=bits)
    assert work.amounts and bits.amounts
    assert bits.amounts[0] == 21
    old_work = len(work.amounts)
    old_bits = len(bits.amounts)
    result.at(result.duration // 2, charge_work=work, charge_bits=bits)
    assert len(work.amounts) > old_work
    assert len(bits.amounts) > old_bits

    def refuse(amount: int) -> None:
        raise RuntimeError(f"refused {amount}")

    with pytest.raises(RuntimeError, match="refused 4000001"):
        physical_first_stop("N", 2, 1_000_000, charge_bits=refuse)


def test_boolean_offsets_are_not_admitted() -> None:
    result = physical_first_stop("N", 2, 5)
    with pytest.raises(ValueError, match="outside"):
        result.at(False)


def test_source20_candidate_matches_oeis_and_first_fork() -> None:
    path = Path(__file__).parents[2] / "support" / "oeis" / "b367620.txt"
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == (
        "6b905a1bd72888bfef1bbea65d75c286a0a07e5652f3365a6bddd4a1f1011a5b"
    )
    result = source20_first_stop()
    for row in raw.decode("ascii").splitlines():
        index, value = map(int, row.split())
        assert result.at(index - 1) == value
    assert result.at(0) == 20
    assert result.at(1939) == 100_003
    assert result.duration == 412_987_858
    assert result.at(result.duration) == 19_999_999_918
    assert result.fork_digit == 2
    with pytest.raises(ValueError, match="outside"):
        result.at(result.duration + 1)


def test_first_stop_can_cross_more_than_32_decades_with_work_budget(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Exercise composition only; synthetic rounds do not grant authority."""
    leaf_type = cast(Callable[..., object], private_test_attribute(writer, "_Leaf"))
    round_type = cast(Callable[..., object], private_test_attribute(writer, "_Round"))

    def synthetic_round(
        chart: BoundaryChart,
        exponent: int,
        charge_work: Callable[[int], None] | None,
        _charge_bits: Callable[[int], None] | None,
    ) -> object:
        if charge_work is not None:
            charge_work(1)
        start = chart.coordinate
        fragment = PhysicalFragment(start, 1, 1, 1)
        leaf = leaf_type((fragment,), 1, start, start + 1)
        return round_type(
            leaf,
            BoundaryChart("entry", 1, 0, start + 1),
            exponent + 1,
            7 if exponent == 45 else None,
            exponent == 45,
        )

    monkeypatch.setattr(writer, "_round", synthetic_round)
    result = physical_first_stop("N", 2, 5)
    assert result.elapsed_decades == 40
    assert result.duration == 41
    assert result.at(0) == 1 and result.at(41) == 42
    assert result.fork_digit == 7

    remaining = 8

    def bounded_work(amount: int) -> None:
        nonlocal remaining
        remaining -= amount
        if remaining < 0:
            raise ValueError("test work budget exhausted")

    with pytest.raises(ValueError, match="work budget exhausted"):
        physical_first_stop("N", 2, 5, charge_work=bounded_work)

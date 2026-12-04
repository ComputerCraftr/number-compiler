"""Independent physical checks for pointed Mahler graph repetition."""

from __future__ import annotations

from fractions import Fraction
from inspect import getattr_static
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.consumer_pullback import ExactRational
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_powered_graph import (
    certify_graph_row,
    powered_graph,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm


def _port(source: int, tail: Fraction) -> tuple[int, int]:
    return (
        10 * (source % 10) + (10 * tail.numerator // tail.denominator),
        source // 10 % 2,
    )


def _literal(
    source: int, tail: Fraction, steps: int
) -> tuple[int, Fraction, tuple[tuple[int, int], ...]]:
    ports = [_port(source, tail)]
    for _ in range(steps):
        parity = source & 1
        source = (3 * source + parity) // 2
        tail = (3 * tail - parity) / 2
        ports.append(_port(source, tail))
    return source, tail, tuple(ports)


def test_selected_source_two_copy_graph_row_and_guard() -> None:
    term = AntihydraArithmeticTerm(254, shared_cache=False)
    result = term.result()
    before_nodes = result.ledger.nodes
    outcome = powered_graph(result, Fraction(1, 57), 2)
    assert outcome["status"] == "available"
    assert outcome["source"] == result.h - 1
    assert outcome["port"] == (60, 1)
    assert outcome["physical_ticks"] == 4
    assert outcome["row_ticks"] == 2
    assert outcome["final_fraction"] == "27/304"
    target, tail, ports = _literal(result.h - 1, Fraction(1, 57), 4)
    assert outcome["endpoint"] == target
    assert str(tail) == outcome["final_fraction"]
    assert ports[:3] == ports[2:]
    assert result.ledger.nodes == before_nodes


@pytest.mark.parametrize("source_residue", (16, 64))
def test_catalogue_matches_pointed_ports_through_bounded_repetitions(
    source_residue: int,
) -> None:
    rng = Random(81032)
    for _ in range(200):
        source = source_residue + 80 * rng.randrange(1, 1 << 20)
        tail = Fraction(rng.randrange(0, 12), 1000)
        exact = ExactRational(tail.numerator, tail.denominator)
        for copies in (1, 2, 3, 4):
            endpoint, final, ports = _literal(source, tail, 2 * copies)
            admitted = all(
                ports[index * 2 : index * 2 + 3] == ports[:3] for index in range(copies)
            )
            applied = certify_graph_row(
                source, exact, copies, reserve_bits=lambda _: None
            )
            assert (applied is not None) is admitted
            if applied is not None:
                _, action, actual, actual_tail = applied
                assert action.extent == 2 * copies
                assert actual == endpoint
                assert Fraction(actual_tail.numerator, actual_tail.denominator) == final


def test_stale_source_and_budget_are_rejected() -> None:
    term = AntihydraArithmeticTerm(254, shared_cache=False)
    result = term.result()
    original = result.h
    try:
        object.__setattr__(result, "h", original + 1)
        with pytest.raises(ValueError):
            powered_graph(result, Fraction(1, 57), 2)
    finally:
        object.__setattr__(result, "h", original)
    result.ledger.max_nodes = result.ledger.nodes
    with pytest.raises(BlockContextBudgetExceeded):
        powered_graph(result, Fraction(1, 57), 2)


def test_failure_during_power_releases_scratch(monkeypatch: pytest.MonkeyPatch) -> None:
    result = AntihydraArithmeticTerm(254, shared_cache=False).result()
    before = result.ledger.nodes

    def refuse(*_args: object, **_kwargs: object) -> MahlerJointFutureAction:
        raise RuntimeError("failed publication")

    monkeypatch.setattr(MahlerJointFutureAction, "zero_run", refuse)
    with pytest.raises(RuntimeError, match="failed publication"):
        powered_graph(result, Fraction(1, 57), 2)
    assert result.ledger.nodes == before


def test_invalid_fraction_or_copy_bound_does_not_issue_graph() -> None:
    result = AntihydraArithmeticTerm(0, shared_cache=False).result()
    assert powered_graph(result, Fraction(1, 2), 1)["status"] == "unavailable"
    for copies in (0, -1, True):
        with pytest.raises(ValueError):
            powered_graph(result, Fraction(1, 4), copies)
    assert powered_graph(result, Fraction(1, 4), 2049)["status"] == "unavailable"


def test_wide_source_graph_joins_checked_zero_sections(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    copies = 2049
    source = 1 << 4102
    tail = Fraction(1, 1 << 4103)
    requested: list[int] = []
    reserved: list[int] = []
    original = MahlerJointFutureAction.zero_run

    def issued(length: int, **kwargs: int) -> MahlerJointFutureAction:
        requested.append(length)
        return original(length, **kwargs)

    monkeypatch.setattr(MahlerJointFutureAction, "zero_run", issued)
    applied = certify_graph_row(
        source,
        ExactRational(tail.numerator, tail.denominator),
        copies,
        reserve_bits=reserved.append,
    )
    assert applied is not None
    _, action, endpoint, final = applied
    assert not isinstance(action, MahlerJointFutureAction)
    assert requested == [4096, 2]
    assert reserved[0] >= source.bit_length() + tail.denominator.bit_length()
    assert reserved[-1] >= 32 * action.extent
    assert action.extent == 4098
    literal_endpoint, literal_tail, ports = _literal(source, tail, action.extent)
    assert endpoint == literal_endpoint
    assert Fraction(final.numerator, final.denominator) == literal_tail
    assert all(ports[i * 2 : i * 2 + 3] == ports[:3] for i in range(copies))
    assert (
        certify_graph_row(
            source + 80,
            ExactRational(tail.numerator, tail.denominator),
            copies,
            reserve_bits=lambda _: None,
        )
        is None
    )
    # The upper boundary is excluded on the last physical graph port.
    upper = action.guard.upper
    assert not action.admits(source, upper)
    assert certify_graph_row(source, upper, copies, reserve_bits=lambda _: None) is None
    _, _, boundary_ports = _literal(
        source, Fraction(upper.numerator, upper.denominator), action.extent
    )
    assert next(i for i, port in enumerate(boundary_ports) if port[0] % 10) == 4098
    assert not action.admits(source + 80, ExactRational(0))
    object.__setattr__(action, "gain", action.gain + 2)
    with pytest.raises(ValueError, match="source or action changed"):
        action.admits(source, ExactRational(0))


def test_wide_source_graph_reserves_before_issuing_zero_segments(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def refuse(bits: int) -> None:
        if bits > 200_000:
            raise BlockContextBudgetExceeded("wide graph scratch refused")

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("zero-run allocation preceded scratch admission")

    monkeypatch.setattr(MahlerJointFutureAction, "zero_run", forbidden)
    with pytest.raises(BlockContextBudgetExceeded, match="wide graph scratch"):
        certify_graph_row(
            1 << 4102,
            ExactRational(1, 1 << 4103),
            2049,
            reserve_bits=refuse,
        )
    # The source-width check is applied before constructing the requested
    # power even when the requested copy count has thousands of bits.
    assert (
        certify_graph_row(
            16,
            ExactRational(0),
            1 << 4096,
            reserve_bits=lambda _: None,
        )
        is None
    )


def test_wide_graph_exact_multiple_uses_identity_remainder() -> None:
    copies = 4096
    source = 1 << 8196
    applied = certify_graph_row(
        source, ExactRational(0), copies, reserve_bits=lambda _: None
    )
    assert applied is not None
    _, action, endpoint, final = applied
    assert not isinstance(action, MahlerJointFutureAction)
    assert action.extent == 8192
    assert action.gain == 3**8192
    assert endpoint == 16 * 3**8192
    assert final == ExactRational(0)


def test_long_source_row_uses_zero_run_without_occurrence_joins(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    copies = 128
    source = 1 << 260
    tail = Fraction(1, 1 << 261)
    q = ExactRational(tail.numerator, tail.denominator)

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("source occurrence discovery was called")

    monkeypatch.setattr(MahlerJointFutureAction, "then", forbidden)
    monkeypatch.setattr(MahlerJointFutureAction, "from_source_prefix", forbidden)
    applied = certify_graph_row(source, q, copies, reserve_bits=lambda _: None)
    assert applied is not None
    _, powered, endpoint, final = applied
    actual, fraction, ports = _literal(source, tail, 2 * copies)
    assert endpoint == actual
    assert Fraction(final.numerator, final.denominator) == fraction
    assert powered.extent == 2 * copies
    for index in range(copies):
        assert ports[index * 2 : index * 2 + 3] == ports[:3]


def test_returned_port_does_not_admit_an_unchecked_adjoining_copy() -> None:
    tail = ExactRational(0)
    first = certify_graph_row(16, tail, 1, reserve_bits=lambda _: None)
    assert first is not None
    assert isinstance(first[1], MahlerJointFutureAction)
    _, _, endpoint, final = first
    assert endpoint == 36
    assert _port(endpoint, Fraction(0)) == _port(16, Fraction(0))
    assert certify_graph_row(16, tail, 2, reserve_bits=lambda _: None) is None
    assert certify_graph_row(endpoint, final, 1, reserve_bits=lambda _: None) is None


def test_zero_run_graph_action_equals_ordered_two_tick_power() -> None:
    tail = ExactRational(0)
    first = certify_graph_row(16, tail, 1, reserve_bits=lambda _: None)
    assert first is not None
    for copies in range(1, 17):
        source = 1 << (2 * copies + 4)
        applied = certify_graph_row(source, tail, copies, reserve_bits=lambda _: None)
        assert applied is not None
        root = first[1]
        assert isinstance(root, MahlerJointFutureAction)
        assert applied[1] == root.power(copies)


def test_rotated_port_requires_its_own_source_and_fraction() -> None:
    even_row = certify_graph_row(
        1 << 12, ExactRational(1, 100000), 2, reserve_bits=lambda _: None
    )
    assert even_row is not None and even_row[0].entry == (60, 1)
    source = 1 << 12
    following = source * 3 // 2
    tail = ExactRational(3, 200000)
    rotated = certify_graph_row(following, tail, 1, reserve_bits=lambda _: None)
    assert rotated is not None and rotated[0].entry == (40, 0)
    assert (
        certify_graph_row(source, ExactRational(1, 5), 2, reserve_bits=lambda _: None)
        is None
    )
    assert (
        certify_graph_row(
            source + 40, ExactRational(1, 100000), 2, reserve_bits=lambda _: None
        )
        is None
    )


def test_mutated_catalogue_operator_is_rejected_and_scratch_released() -> None:
    result = AntihydraArithmeticTerm(254, shared_cache=False).result()
    from number_compiler.sequences.antihydra import mahler_powered_graph

    action: object = getattr_static(mahler_powered_graph, "_ROW_ACTION")
    assert isinstance(action, MahlerJointFutureAction)
    original_gain = action.gain
    before = result.ledger.nodes
    try:
        object.__setattr__(action, "_gain", original_gain + 2)
        with pytest.raises(ValueError, match="catalogue operator has changed"):
            powered_graph(result, Fraction(1, 57), 2)
        assert result.ledger.nodes == before
    finally:
        object.__setattr__(action, "_gain", original_gain)

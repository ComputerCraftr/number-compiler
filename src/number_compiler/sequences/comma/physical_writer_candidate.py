"""Rank-free physical first-stop writer candidate for comma boundaries.

This executable construction is not a production authority. Its first-stop
composition still requires the native source and Future proofs.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from typing import Literal, TypeAlias

from number_compiler.sequences.comma.arithmetic import (
    classify_near_port,
    comma_children,
    cycle_transfer,
    decimal_sector,
    phase_prefix_displacement,
    safe_complete_cycles_from_sector,
)
from number_compiler.sequences.comma.boundary_chart import (
    BoundaryChart,
    ChartWeight,
    chart_step,
    initial_chart,
)

Charge = Callable[[int], None] | None


def _charge(callback: Charge, amount: int) -> None:
    if callback is not None:
        callback(amount)


def _scale(exponent: int, charge_bits: Charge) -> int:
    # 10**n has fewer than 4*n+1 bits; charge before materializing it.
    _charge(charge_bits, 4 * exponent + 1)
    return int(10**exponent)


@dataclass(frozen=True, slots=True)
class PhysicalFragment:
    """A fixed-sector physical prefix with exact source and edge count."""

    source: int
    leading: int
    steps: int
    strict_increment: int | None = None

    def at(
        self, offset: int, *, charge_work: Charge = None, charge_bits: Charge = None
    ) -> int:
        if type(offset) is not int or not 0 <= offset <= self.steps:
            raise ValueError("offset is outside the physical fragment")
        _charge(charge_work, 1)
        _charge(charge_bits, self.source.bit_length() + offset.bit_length() + 16)
        if self.strict_increment is not None:
            return self.source + offset * self.strict_increment
        return self.source + phase_prefix_displacement(
            self.leading, self.source % 10, offset
        )


@dataclass(frozen=True, slots=True)
class _Leaf:
    fragments: tuple[PhysicalFragment, ...]
    duration: int
    source: int
    target: int


@dataclass(frozen=True, slots=True)
class _Join:
    left: _Node
    right: _Node
    duration: int
    source: int
    target: int


_Node: TypeAlias = _Leaf | _Join


def _join(left: _Node, right: _Node, charge_work: Charge, charge_bits: Charge) -> _Join:
    _charge(charge_work, 1)
    _charge(charge_bits, left.duration.bit_length() + right.duration.bit_length())
    if left.target != right.source:
        raise ArithmeticError("physical writer fragments do not join")
    return _Join(left, right, left.duration + right.duration, left.source, right.target)


def _iter_fragments(node: _Node) -> Iterator[PhysicalFragment]:
    if isinstance(node, _Leaf):
        yield from node.fragments
    else:
        yield from _iter_fragments(node.left)
        yield from _iter_fragments(node.right)


@dataclass(frozen=True, slots=True)
class PhysicalStop:
    """First terminal and its balanced weighted path, including both endpoints."""

    _tree: _Node
    source: int
    terminal: int
    exponent: int
    fork_digit: int | None
    elapsed_decades: int

    @property
    def duration(self) -> int:
        return self._tree.duration

    def iter_fragments(self) -> Iterator[PhysicalFragment]:
        """Inspect bounded round fragments without flattening the writer."""
        return _iter_fragments(self._tree)

    def visit_prefix(
        self,
        offset: int,
        visit: Callable[[PhysicalFragment, int], None],
    ) -> None:
        """Visit only represented weighted fragment prefixes, never literal steps."""
        if type(offset) is not int or not 0 <= offset <= self.duration:
            raise ValueError("offset is outside the physical path")
        if not callable(visit):
            raise TypeError("physical prefix needs a fragment visitor")
        remaining = offset
        for fragment in self.iter_fragments():
            if remaining == 0:
                break
            taken = min(remaining, fragment.steps)
            visit(fragment, taken)
            remaining -= taken
        if remaining:
            raise ArithmeticError("physical fragments do not cover their duration")

    def at(
        self, offset: int, *, charge_work: Charge = None, charge_bits: Charge = None
    ) -> int:
        if type(offset) is not int or not 0 <= offset <= self.duration:
            raise ValueError("offset is outside the physical path")
        node = self._tree
        while isinstance(node, _Join):
            _charge(charge_work, 1)
            _charge(charge_bits, offset.bit_length() + node.left.duration.bit_length())
            if offset <= node.left.duration:
                node = node.left
            else:
                offset -= node.left.duration
                node = node.right
        for fragment in node.fragments:
            _charge(charge_work, 1)
            if offset <= fragment.steps:
                return fragment.at(
                    offset, charge_work=charge_work, charge_bits=charge_bits
                )
            offset -= fragment.steps
        return node.target


@dataclass(frozen=True, slots=True)
class _Round:
    tree: _Leaf
    chart: BoundaryChart
    exponent: int
    fork_digit: int | None
    stopped: bool


def _chart_value(chart: BoundaryChart, exponent: int, charge_bits: Charge) -> int:
    scale = _scale(exponent + chart.delta, charge_bits)
    if chart.kind == "entry":
        return chart.leading * scale + chart.coordinate
    return (chart.leading + 1) * scale - chart.coordinate


def _weight_value(weight: ChartWeight, exponent: int, charge_bits: Charge) -> int:
    scaled = (
        0
        if weight.scale == 0
        else weight.scale * _scale(exponent + weight.exponent_delta, charge_bits)
    )
    _charge(charge_bits, scaled.bit_length() + weight.offset.bit_length() + 16)
    value, remainder = divmod(scaled + weight.offset, weight.denominator)
    if remainder or value < 0:
        raise ArithmeticError("physical chart weight is not a nonnegative integer")
    return value


def _check_progress(chart: BoundaryChart, target: BoundaryChart) -> None:
    if chart.kind == "entry":
        valid = (
            target.kind == "near"
            and target.leading == chart.leading
            and target.delta == chart.delta
        )
    elif target.kind == "near":
        valid = (
            target.leading == chart.leading
            and target.delta == chart.delta
            and 0 < target.coordinate < chart.coordinate
        )
    else:
        valid = target.leading == (
            chart.leading % 9
        ) + 1 and target.delta == chart.delta + int(chart.leading == 9)
    if not valid:
        raise ArithmeticError("physical chart does not make strict sector progress")


def _round(
    chart: BoundaryChart, exponent: int, charge_work: Charge, charge_bits: Charge
) -> _Round:
    """Follow one decade by grouped Entry and Near transfers."""
    fragments: list[PhysicalFragment] = []
    source = _chart_value(chart, exponent, charge_bits)
    duration = 0
    target: BoundaryChart | None
    while True:
        _charge(charge_work, 1)
        if chart.kind == "near" and chart.coordinate > (
            10 * ((-chart.coordinate) % 10) + chart.leading + int(chart.leading < 9)
        ):
            near = classify_near_port(
                chart.leading,
                chart.coordinate,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            steps = near.physical_steps
            if steps <= 0:
                raise ArithmeticError("grouped Near prefix has no physical progress")
            target = BoundaryChart(
                "near", chart.leading, chart.delta, near.terminal_headroom
            )
            fork_digit = None
            strict_increment = None
        else:
            move = chart_step(exponent % 924, chart, charge_bits=charge_bits)
            steps = _weight_value(move.weight, exponent, charge_bits)
            target = move.next_chart
            fork_digit = move.fork_a
            strict_increment = move.literal_increment if chart.kind == "near" else None
        if target is not None:
            _check_progress(chart, target)
        if steps:
            fragment = PhysicalFragment(
                _chart_value(chart, exponent, charge_bits),
                chart.leading,
                steps,
                strict_increment,
            )
            if target is None or fragment.at(
                steps, charge_work=charge_work, charge_bits=charge_bits
            ) != _chart_value(target, exponent, charge_bits):
                raise ArithmeticError(
                    "physical fragment does not reach its chart target"
                )
            fragments.append(fragment)
            _charge(charge_bits, duration.bit_length() + steps.bit_length())
            duration += steps
        if target is None:
            leaf = _Leaf(
                tuple(fragments),
                duration,
                source,
                _chart_value(chart, exponent, charge_bits),
            )
            return _Round(leaf, chart, exponent, fork_digit, True)
        if target.delta != chart.delta:
            if target.delta != 1 or target.kind != "entry" or target.leading != 1:
                raise ArithmeticError("invalid physical decade crossing")
            leaf = _Leaf(
                tuple(fragments),
                duration,
                source,
                _chart_value(target, exponent, charge_bits),
            )
            return _Round(
                leaf,
                BoundaryChart("entry", 1, 0, target.coordinate),
                exponent + 1,
                None,
                False,
            )
        chart = target


def _dyadic(
    level: int,
    chart: BoundaryChart,
    exponent: int,
    charge_work: Charge,
    charge_bits: Charge,
) -> tuple[_Node, _Round, int]:
    """Compose 2**level source decades, retaining the first terminal."""
    _charge(charge_work, 1)
    if level == 0:
        result = _round(chart, exponent, charge_work, charge_bits)
        return result.tree, result, 0 if result.stopped else 1
    first, result, crossed = _dyadic(
        level - 1, chart, exponent, charge_work, charge_bits
    )
    if result.stopped:
        return first, result, crossed
    later, result, more = _dyadic(
        level - 1, result.chart, result.exponent, charge_work, charge_bits
    )
    return _join(first, later, charge_work, charge_bits), result, crossed + more


def _compose_first_stop(
    chart: BoundaryChart,
    exponent: int,
    charge_work: Charge,
    charge_bits: Charge,
) -> tuple[_Node, _Round, int]:
    """Compose expanding dyadic blocks until the first physical terminal."""
    if charge_work is None:
        spent = 0

        def bounded_work(amount: int) -> None:
            nonlocal spent
            spent += amount
            if spent > 1_000_000:
                raise ValueError("physical first-stop work budget exceeded")

        charge_work = bounded_work
    tree: _Node | None = None
    crossed = 0
    level = 0
    while True:
        block, result, more = _dyadic(level, chart, exponent, charge_work, charge_bits)
        tree = block if tree is None else _join(tree, block, charge_work, charge_bits)
        crossed += more
        if result.stopped:
            return tree, result, crossed
        chart, exponent = result.chart, result.exponent
        level += 1


def physical_first_stop(
    kind: Literal["N", "Z"],
    digit: int,
    exponent: int,
    *,
    charge_work: Charge = None,
    charge_bits: Charge = None,
) -> PhysicalStop:
    """Construct the first physical fork or landmine from one boundary."""
    if type(exponent) is not int or exponent < 5:
        raise ValueError("comma boundary exponent must be at least five")
    chart = initial_chart(kind, digit)
    tree, result, crossed = _compose_first_stop(
        chart, exponent, charge_work, charge_bits
    )
    return PhysicalStop(
        tree, tree.source, tree.target, result.exponent, result.fork_digit, crossed
    )


def source20_first_stop(
    *, charge_work: Charge = None, charge_bits: Charge = None
) -> PhysicalStop:
    """Construct the rank-free source-20 candidate through its first fork.

    Before exponent five, complete fixed-digit cycles are skipped by exact
    displacement and strict Near prefixes are grouped before a sector seam. The rest uses the balanced source writer.
    """
    value = 20
    fragments: list[PhysicalFragment] = []
    duration = 0
    while value < 100_000:
        _charge(charge_work, 1)
        _charge(charge_bits, value.bit_length() + 32)
        sector = decimal_sector(value)
        steps = 0
        if sector.exponent >= 2:
            transfer = cycle_transfer(sector.leading, sector.digit)
            cycles = safe_complete_cycles_from_sector(
                sector.leading, sector.digit, sector.headroom, transfer, sector.headroom
            )
            steps = cycles * transfer.period
            strict_guard = 10 * sector.digit + sector.leading + int(sector.leading < 9)
            if steps == 0 and sector.headroom > strict_guard:
                steps = classify_near_port(
                    sector.leading,
                    sector.headroom,
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                ).physical_steps
        if steps:
            fragment = PhysicalFragment(value, sector.leading, steps)
            fragments.append(fragment)
            value = fragment.at(steps, charge_work=charge_work, charge_bits=charge_bits)
            duration += steps
            continue
        children = comma_children(value)
        if len(children) != 1:
            raise ArithmeticError("source-20 small prefix is not uniquely determined")
        successor = children[0]
        fragments.append(PhysicalFragment(value, 1, 1, successor - value))
        value = successor
        duration += 1
    if value != 100_003 or duration != 1_939:
        raise ArithmeticError("source-20 prefix does not reach the checked p5 entry")
    prelude = _Leaf(tuple(fragments), duration, 20, value)
    later, result, crossed = _compose_first_stop(
        BoundaryChart("entry", 1, 0, 3), 5, charge_work, charge_bits
    )
    tree = _join(prelude, later, charge_work, charge_bits)
    if tree.duration != 412_987_858 or tree.target != 19_999_999_918:
        raise ArithmeticError("source-20 first stop does not match the checked receipt")
    return PhysicalStop(
        tree, tree.source, tree.target, result.exponent, result.fork_digit, crossed
    )

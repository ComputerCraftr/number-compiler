"""Rank-free physical first-stop writer candidate for comma boundaries.

This executable construction is not a production authority.  Its bounded
receiver composition still requires the native source and Future proofs.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from number_compiler.sequences.comma.arithmetic import (
    classify_near_port,
    phase_prefix_displacement,
)
from number_compiler.sequences.comma.boundary_chart import (
    BoundaryChart,
    ChartWeight,
    chart_step,
    initial_chart,
)


@dataclass(frozen=True, slots=True)
class PhysicalFragment:
    """A fixed-sector physical prefix with exact source and edge count."""

    source: int
    leading: int
    steps: int
    strict_increment: int | None = None

    def at(self, offset: int) -> int:
        if type(offset) is not int or not 0 <= offset <= self.steps:
            raise ValueError("offset is outside the physical fragment")
        if self.strict_increment is not None:
            return self.source + offset * self.strict_increment
        return self.source + phase_prefix_displacement(
            self.leading, self.source % 10, offset
        )


@dataclass(frozen=True, slots=True)
class PhysicalStop:
    """First terminal and its literal path, including both endpoints."""

    fragments: tuple[PhysicalFragment, ...]
    source: int
    terminal: int
    exponent: int
    fork_digit: int | None
    elapsed_decades: int

    @property
    def duration(self) -> int:
        return sum(fragment.steps for fragment in self.fragments)

    def at(self, offset: int) -> int:
        if type(offset) is not int or not 0 <= offset <= self.duration:
            raise ValueError("offset is outside the physical path")
        for fragment in self.fragments:
            if offset <= fragment.steps:
                return fragment.at(offset)
            offset -= fragment.steps
        return self.terminal


@dataclass(frozen=True, slots=True)
class _Round:
    fragments: tuple[PhysicalFragment, ...]
    chart: BoundaryChart
    exponent: int
    fork_digit: int | None
    stopped: bool


def _chart_value(chart: BoundaryChart, exponent: int) -> int:
    scale = 10 ** (exponent + chart.delta)
    if chart.kind == "entry":
        return chart.leading * scale + chart.coordinate
    return (chart.leading + 1) * scale - chart.coordinate


def _weight_value(weight: ChartWeight, exponent: int) -> int:
    scaled = (
        0
        if weight.scale == 0
        else weight.scale * 10 ** (exponent + weight.exponent_delta)
    )
    value, remainder = divmod(scaled + weight.offset, weight.denominator)
    if remainder or value < 0:
        raise ArithmeticError("physical chart weight is not a nonnegative integer")
    return value


def _round(chart: BoundaryChart, exponent: int) -> _Round:
    """Follow one decade by grouped Entry and Near transfers."""
    fragments: list[PhysicalFragment] = []
    while True:
        if chart.kind == "near" and chart.coordinate > (
            10 * ((-chart.coordinate) % 10) + chart.leading + int(chart.leading < 9)
        ):
            near = classify_near_port(chart.leading, chart.coordinate)
            steps = near.physical_steps
            target = BoundaryChart(
                "near", chart.leading, chart.delta, near.terminal_headroom
            )
            fork_digit = None
            strict_increment = None
        else:
            move = chart_step(exponent % 924, chart)
            steps = _weight_value(move.weight, exponent)
            target = move.next_chart
            fork_digit = move.fork_a
            strict_increment = move.literal_increment if chart.kind == "near" else None
        if steps:
            fragment = PhysicalFragment(
                _chart_value(chart, exponent), chart.leading, steps, strict_increment
            )
            if target is None or fragment.at(steps) != _chart_value(target, exponent):
                raise ArithmeticError(
                    "physical fragment does not reach its chart target"
                )
            fragments.append(fragment)
        if target is None:
            return _Round(tuple(fragments), chart, exponent, fork_digit, True)
        if target.delta != chart.delta:
            if target.delta != 1 or target.kind != "entry" or target.leading != 1:
                raise ArithmeticError("invalid physical decade crossing")
            return _Round(
                tuple(fragments),
                BoundaryChart("entry", 1, 0, target.coordinate),
                exponent + 1,
                None,
                False,
            )
        chart = target


def _dyadic(
    level: int, chart: BoundaryChart, exponent: int
) -> tuple[list[PhysicalFragment], _Round, int]:
    """Compose 2**level source decades, retaining the first terminal."""
    if level == 0:
        result = _round(chart, exponent)
        return list(result.fragments), result, 0 if result.stopped else 1
    fragments, result, crossed = _dyadic(level - 1, chart, exponent)
    if result.stopped:
        return fragments, result, crossed
    later, result, more = _dyadic(level - 1, result.chart, result.exponent)
    return fragments + later, result, crossed + more


def physical_first_stop(
    kind: Literal["N", "Z"], digit: int, exponent: int
) -> PhysicalStop:
    """Construct the first physical fork or landmine from one boundary."""
    if type(exponent) is not int or exponent < 5:
        raise ValueError("comma boundary exponent must be at least five")
    chart = initial_chart(kind, digit)
    source = _chart_value(chart, exponent)
    first = _round(chart, exponent)
    fragments = list(first.fragments)
    crossed = 0 if first.stopped else 1
    result = first
    if not result.stopped:
        later, result, more = _dyadic(5, result.chart, result.exponent)
        fragments.extend(later)
        crossed += more
    if not result.stopped:
        raise ArithmeticError("symbolic receiver remained open after 32 decades")
    return PhysicalStop(
        tuple(fragments),
        source,
        _chart_value(result.chart, result.exponent),
        result.exponent,
        result.fork_digit,
        crossed,
    )

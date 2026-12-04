"""Source-bound powers of the certified 60/40 Mahler graph row.

The immutable row definition is shared across receiving sources.  Its
application separately checks the source cylinder, the fractional interval,
the full ordered port sequence, and every requested repeat.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.consumer_pullback import (
    ExactRational,
    HalfOpenInterval,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
    MahlerSourceBoundSafetyAction,
)
from number_compiler.sequences.antihydra.runtime import ArithmeticResult

if TYPE_CHECKING:
    from collections.abc import Callable


MAX_GRAPH_PATH_COPIES: Final[int] = 4096 // 2
_GRAPH_PATH_ACTIONS: Final[str] = "mahler_graph_path_actions"
_GRAPH_ZERO_SECTIONS: Final[str] = "mahler_graph_zero_issued_sections"
_SEGMENTED_GRAPH_ISSUER = object()


@dataclass(frozen=True, slots=True, init=False)
class _SegmentedZeroGraph:
    """Graph-only response from consecutive checked zero-run actions."""

    source: int
    extent: int
    gain: int
    guard: HalfOpenInterval
    innovation: int
    _binding: tuple[object, ...]

    def __init__(self) -> None:
        raise TypeError("segmented graph actions require a checked source")

    @classmethod
    def _issue(
        cls,
        source: int,
        extent: int,
        gain: int,
        guard: HalfOpenInterval,
        *,
        issuer: object,
    ) -> _SegmentedZeroGraph:
        if issuer is not _SEGMENTED_GRAPH_ISSUER:
            raise TypeError("segmented graph actions require a checked source")
        result = object.__new__(cls)
        binding = (
            _SEGMENTED_GRAPH_ISSUER,
            source,
            extent,
            gain,
            guard.lower.numerator,
            guard.lower.denominator,
            guard.upper.numerator,
            guard.upper.denominator,
        )
        for name, value in (
            ("source", source),
            ("extent", extent),
            ("gain", gain),
            ("guard", guard),
            ("innovation", 0),
            ("_binding", binding),
        ):
            object.__setattr__(result, name, value)
        return result

    def admits(self, source: int, tail: ExactRational) -> bool:
        if (
            self._binding
            != (
                _SEGMENTED_GRAPH_ISSUER,
                self.source,
                self.extent,
                self.gain,
                self.guard.lower.numerator,
                self.guard.lower.denominator,
                self.guard.upper.numerator,
                self.guard.upper.denominator,
            )
            or self.innovation != 0
        ):
            raise ValueError("segmented graph source or action changed")
        return (
            type(source) is int
            and source == self.source
            and (source & -source).bit_length() - 1 >= self.extent
            and self.guard.contains(tail)
        )

    def apply(self, source: int, tail: ExactRational) -> tuple[int, ExactRational]:
        if not self.admits(source, tail):
            raise ValueError("segmented graph action requires its source and guard")
        return (
            (self.gain * source) >> self.extent,
            ExactRational(self.gain * tail.numerator, tail.denominator << self.extent),
        )


@dataclass(frozen=True, slots=True)
class _GraphRow:
    entry: tuple[int, int]
    source_residue: int


# Port = (integer units and fractional tenths, integer tens parity).
# The 00 parity action visits 60 -> 40 -> 60 or its rotation.
_GRAPH_ROWS: Final[tuple[_GraphRow, ...]] = (
    _GraphRow((60, 1), 16),
    _GraphRow((40, 0), 64),
)


def _port(integer: int, tail: ExactRational) -> tuple[int, int]:
    digit = 10 * tail.numerator // tail.denominator
    return (10 * (integer % 10) + digit, integer // 10 % 2)


def _row_action() -> MahlerJointFutureAction:
    """The exact 00 action with every fractional tenth in the 0 port."""
    action = MahlerJointFutureAction.zero_run(2)
    return MahlerJointFutureAction.with_gain(
        action.extent,
        action.residue,
        action.innovation,
        action.guard.intersect(
            HalfOpenInterval(ExactRational(0), ExactRational(2, 45))
        ),
        action.safety,
        action.gain,
    )


_ROW_ACTION: Final[MahlerJointFutureAction] = _row_action()


def _require_row_action(action: MahlerJointFutureAction) -> None:
    """Verify the immutable catalogue operator before applying it."""
    if (
        type(action) is not MahlerJointFutureAction
        or type(action.guard) is not HalfOpenInterval
        or type(action.guard.lower) is not ExactRational
        or type(action.guard.upper) is not ExactRational
        or type(action.safety) is not MahlerSourceBoundSafetyAction
    ):
        raise ValueError("graph catalogue operator has changed")
    try:
        snapshot = (
            action.extent,
            action.residue,
            action.innovation,
            action.gain,
            action.guard.lower.numerator,
            action.guard.lower.denominator,
            action.guard.upper.numerator,
            action.guard.upper.denominator,
            action.safety.extent,
            action.safety.offset_hat,
            action.safety.cap_hat,
        )
    except AssertionError as error:
        raise ValueError("graph catalogue operator has changed") from error
    if any(type(value) is not int for value in snapshot) or snapshot != (
        2,
        0,
        0,
        9,
        0,
        1,
        2,
        45,
        2,
        0,
        36,
    ):
        raise ValueError("graph catalogue operator has changed")


def _selected_row(source: int, tail: ExactRational) -> _GraphRow | None:
    entry = _port(source, tail)
    for row in _GRAPH_ROWS:
        if row.entry == entry and source % 80 == row.source_residue:
            return row
    return None


def certify_graph_row(
    source: int,
    tail: ExactRational,
    copies: int,
    *,
    reserve_bits: Callable[[int], None],
) -> (
    tuple[_GraphRow, MahlerJointFutureAction | _SegmentedZeroGraph, int, ExactRational]
    | None
):
    """Bind a closed operator to one source before powering its response."""
    if type(source) is not int or source <= 0 or type(tail) is not ExactRational:
        raise TypeError("graph row requires a positive integer and an exact rational")
    if type(copies) is not int or copies < 1:
        raise ValueError("powered graph requires a positive copy count")
    if not callable(reserve_bits):
        raise TypeError("graph row requires a scratch owner")
    inlet_bits = (
        source.bit_length()
        + abs(tail.numerator).bit_length()
        + tail.denominator.bit_length()
    )
    reserve_bits(8 * (inlet_bits + 256))
    row = _selected_row(source, tail)
    if row is None:
        return None
    action = _ROW_ACTION
    _require_row_action(action)
    if not action.admits(source, tail):
        return None
    duration = action.extent * copies
    # A full closed row needs two extra source bits. Refuse before allocating
    # a wide power or shift when the authenticated source cannot supply them.
    if duration + 2 > source.bit_length() - 1:
        return None
    reserve_bits(8 * (inlet_bits + 32 * duration + 512))
    if source % (1 << (duration + 2)):
        return None
    powered: MahlerJointFutureAction | _SegmentedZeroGraph
    if copies == 1:
        powered = action
    else:
        # The admitted source has a zero parity word for the complete span.
        # The shared zero-run owner supplies its gain and ordered safety action;
        # the graph port additionally requires the final fractional digit zero.
        if duration <= MAX_MAHLER_SOURCE_EXTENT:
            zero = MahlerJointFutureAction.zero_run(duration)
            graph_guard = HalfOpenInterval(
                ExactRational(0), ExactRational(1 << duration, 10 * zero.gain)
            )
            powered = MahlerJointFutureAction.with_gain(
                zero.extent,
                zero.residue,
                zero.innovation,
                graph_guard,
                zero.safety,
                zero.gain,
            )
        else:
            whole, remainder = divmod(duration, MAX_MAHLER_SOURCE_EXTENT)
            block = MahlerJointFutureAction.zero_run(MAX_MAHLER_SOURCE_EXTENT)
            gain = block.gain**whole
            if remainder:
                last = MahlerJointFutureAction.zero_run(remainder)
                gain *= last.gain
            graph_guard = HalfOpenInterval(
                ExactRational(0), ExactRational(1 << duration, 10 * gain)
            )
            powered = _SegmentedZeroGraph._issue(
                source, duration, gain, graph_guard, issuer=_SEGMENTED_GRAPH_ISSUER
            )
    if not powered.admits(source, tail):
        return None
    endpoint, final = powered.apply(source, tail)
    if _port(endpoint, final) != row.entry:
        raise ArithmeticError("certified graph row changed its closed port")
    return row, powered, endpoint, final


def powered_graph(
    result: ArithmeticResult, tail: Fraction, copies: int
) -> dict[str, object]:
    """Apply an admitted 60/40 graph row at the authenticated source."""
    if type(result) is not ArithmeticResult:
        raise TypeError("powered graph requires an issued arithmetic result")
    result.require_source()
    if type(tail) is not Fraction:
        raise TypeError("powered graph requires an exact fractional tail")
    if type(copies) is not int or copies < 1:
        raise ValueError("powered graph requires a positive copy count")
    source = result.h - 1
    unavailable: dict[str, object] = {
        "status": "unavailable",
        "source": source,
        "requested_copies": copies,
        "coverage": "60-40-closed-row",
        "clock_unit": "physical-ticks",
    }
    if source <= 0 or not Fraction(0) <= tail < Fraction(1, 2):
        return unavailable
    exact = ExactRational(tail.numerator, tail.denominator)
    scratch = RunArithmeticWorkspace.for_ledger(result.ledger, "mahler_graph")
    with scratch.scope():
        applied = certify_graph_row(
            source, exact, copies, reserve_bits=scratch.require_bits
        )
        if applied is None:
            return unavailable
        row, action, endpoint, final = applied
        if type(action) is _SegmentedZeroGraph:
            remainder = action.extent % MAX_MAHLER_SOURCE_EXTENT
            result.ledger.bump(_GRAPH_ZERO_SECTIONS, 1 + bool(remainder))
        return {
            "status": "available",
            "source": source,
            "source_binding": result.source_binding,
            "initial_fraction": str(tail),
            "port": row.entry,
            "requested_copies": copies,
            "row_ticks": 2,
            "physical_ticks": action.extent,
            "endpoint": endpoint,
            "final_fraction": str(Fraction(final.numerator, final.denominator)),
            "weighted_carry": action.innovation,
            "guard": (
                str(
                    Fraction(
                        action.guard.lower.numerator, action.guard.lower.denominator
                    )
                ),
                str(
                    Fraction(
                        action.guard.upper.numerator, action.guard.upper.denominator
                    )
                ),
            ),
            "coverage": "60-40-closed-row",
            "clock_unit": "physical-ticks",
            "source_prefix_ledger_safe": result.first_failure_index is None,
            "source_first_failure_index": result.first_failure_index,
            "physical_continuation_authorized": False,
        }


def finite_graph_path(
    result: ArithmeticResult, tail: Fraction, copies: int
) -> dict[str, object]:
    """Publish a source-selected first edge and exact finite safety path."""
    from number_compiler.sequences.antihydra.mahler_digit_graph import select_digit_edge
    from number_compiler.sequences.antihydra.mahler_finite_safety import (
        FiniteSafetyPacket,
        finite_safety,
    )

    if type(result) is not ArithmeticResult:
        raise TypeError("finite graph path requires an issued arithmetic result")
    result.require_source()
    if type(tail) is not Fraction:
        raise TypeError("finite graph path requires an exact fractional tail")
    if type(copies) is not int or not 1 <= copies <= MAX_GRAPH_PATH_COPIES:
        raise ValueError("finite graph path exceeds its physical tick limit")
    source = result.h - 1
    if source <= 0:
        return {"status": "unavailable", "reason": "source is not positive"}
    edge = select_digit_edge(source, tail)
    safety: FiniteSafetyPacket | None = None
    if edge is not None and copies == 1:
        scratch = RunArithmeticWorkspace.for_ledger(
            result.ledger, "mahler_finite_safety"
        )
        with scratch.scope():
            try:
                scratch.require_bits(
                    32
                    * (
                        source.bit_length()
                        + abs(tail.numerator).bit_length()
                        + tail.denominator.bit_length()
                        + 16
                        + 128
                    )
                )
            except BlockContextBudgetExceeded:
                admitted = False
            else:
                admitted = True
            if admitted:
                result.require_source()
                parity = source & 1
                first = (3 * source + parity) // 2
                next_fraction = (3 * tail - parity) / 2
                if (
                    _port(
                        first,
                        ExactRational(
                            next_fraction.numerator, next_fraction.denominator
                        ),
                    )[0]
                    != edge.destination
                ):
                    raise ArithmeticError("digit edge lost its receiving source")
                action = MahlerJointFutureAction.bit(parity).then(
                    MahlerJointFutureAction.bit(first & 1)
                )
                inlet = ExactRational(tail.numerator, tail.denominator)
                if action.admits(source, inlet):
                    endpoint, final = action.apply(source, inlet)
                    result.source_term.engine.count(_GRAPH_PATH_ACTIONS, 1)
                    safety = {
                        "disposition": "safe-prefix",
                        "requested_ticks": 2,
                        "completed_ticks": 2,
                        "first_unsafe_tick": None,
                        "integer_endpoint": endpoint,
                        "fractional_endpoint": str(
                            Fraction(final.numerator, final.denominator)
                        ),
                        "clock_unit": "physical-recurrence-ticks",
                    }
    if safety is None:
        safety = finite_safety(result, tail, 2 * copies)
    if edge is None and safety["first_unsafe_tick"] not in (0, 1):
        raise ArithmeticError("finite graph refusal disagrees with its safety source")
    if edge is not None and safety["first_unsafe_tick"] in (0, 1):
        raise ArithmeticError("finite graph edge disagrees with its safety source")
    return {
        "status": "available",
        "source": source,
        "source_binding": result.source_binding,
        "initial_fraction": str(tail),
        "requested_copies": copies,
        "row_ticks": 2,
        "closed_row": False,
        "coverage": "source-selected-finite-path",
        "entry_edge": None
        if edge is None
        else {
            "source_residue_mod20": edge.source_residue,
            "origin": edge.origin,
            "destination": edge.destination,
            "carry15": edge.carry15,
            "guard": (str(edge.lower), str(edge.upper)),
        },
        **safety,
        "physical_continuation_authorized": False,
    }

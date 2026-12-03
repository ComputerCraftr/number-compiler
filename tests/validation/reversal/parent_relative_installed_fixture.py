"""Check the installed cut-1140 issuer against literal reflected multiplication."""

from __future__ import annotations

import os
import sys
from contextlib import contextmanager
from dataclasses import replace
from typing import TYPE_CHECKING
from unittest.mock import patch

from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    RelativeRailReadout,
    solve_relative_rails,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.reflected_boundary_return import (
    prepare_parent_cut_1139,
)

if TYPE_CHECKING:
    from collections.abc import Generator, Sequence

    from number_compiler.sequences.double_reverse.reflected_boundary_return import (
        JoinedCutAction,
    )

_ANCHOR = 30763
_PERIOD = 3456
_CUT = 1140
_STATE_BITS = 65536
_EVEN_EMISSIONS = bytes((2 * digit) % 10 for digit in range(256))
_CARRY_OUTLETS = bytes((2 * digit) // 10 if digit < 10 else 0 for digit in range(256))


def _literal_rows(anchor: int, end: int) -> dict[int, tuple[int, bytes]]:
    """Multiply the reversed row, directly emitting each physical digit."""
    row = b"\x01"
    result: dict[int, tuple[int, bytes]] = {}
    for tick in range(end):
        # Work in multiplication order, then put the new row back in line order.
        raw_digits = row.translate(_EVEN_EMISSIONS)
        inlets = b"\0" + row[:-1].translate(_CARRY_OUTLETS)
        emitted = (int.from_bytes(raw_digits) + int.from_bytes(inlets)).to_bytes(
            len(row)
        )
        following = (bytes((row[-1] // 5,)) + emitted[::-1]).lstrip(b"\0") or b"\0"
        if tick >= anchor:
            growth = len(following) - len(row)
            high_left, high_right = row[_CUT - 2 : _CUT]
            low_left = row[growth - _CUT]
            low_right = row[growth - _CUT - 1]
            result[tick] = (
                len(row),
                bytes(
                    (
                        low_left,
                        low_right,
                        high_left,
                        high_right,
                        high_left // 5,
                        low_right // 5,
                        growth,
                    )
                ),
            )
        row = following
    return result


@contextmanager
def _refusal(message: str) -> Generator[None, None, None]:
    try:
        yield
    except ValueError as error:
        assert message in str(error), error
    else:
        raise AssertionError("invalid relative cut was admitted")


def _compare(action: JoinedCutAction, literal: dict[int, tuple[int, bytes]]) -> None:
    for tick, (width, digits) in literal.items():
        label = action.read(tick)
        assert label.anchor_generation == _ANCHOR
        assert (label.generation, label.width, label.position) == (
            tick,
            width,
            _CUT - 1,
        )
        assert (
            bytes(
                (
                    *label.low_pair,
                    *label.high_pair,
                    label.low_incoming_carry,
                    label.high_incoming_carry,
                    label.growth,
                )
            )
            == digits
        )


def _ambiguous_parity(
    parent: Sequence[bytes],
    growth: Sequence[int],
    entries: Sequence[int],
    domains: Sequence[int],
) -> RelativeRailReadout:
    altered = list(domains)
    assert altered[0] & (1 << 8)
    # Nine has the same multiplication threshold as eight. It changes the
    # reflected leading digit because their parity differs.
    altered[0] |= 1 << 9
    return solve_relative_rails(parent, growth, entries, altered)


def _selected_source(mode: str) -> None:
    literal = _literal_rows(_ANCHOR, _ANCHOR + 2 * _PERIOD)
    primitive = tuple(literal[i][1] for i in range(_ANCHOR, _ANCHOR + _PERIOD))
    for divisor in range(1, _PERIOD):
        if _PERIOD % divisor == 0:
            assert any(
                label != primitive[i % divisor] for i, label in enumerate(primitive)
            )

    with DoubleReverseTerm(
        1, _ANCHOR, max_steps=_ANCHOR, max_state_bits=_STATE_BITS
    ) as term:
        with _refusal("issued endpoint"):
            prepare_parent_cut_1139(term)
        term.prepare_endpoint()
        ledger = term.resource_ledger
        before = ledger.nodes, ledger.entries
        assert bool(
            ledger.counters.get(keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS, 0)
        ) == (mode == "native")
        with patch.object(
            DoubleReverseTerm,
            "prepare_endpoint",
            side_effect=AssertionError("replayed source"),
        ):
            with (
                prepare_parent_cut_1139(term) as parent,
                patch.object(
                    DoubleReverseTerm,
                    "issued_symbols",
                    side_effect=AssertionError("reopened the parent's issued collar"),
                ),
            ):
                after_parent = ledger.nodes, ledger.entries
                with _refusal("not issued"):
                    replace(parent)
                if mode == "native":
                    with (
                        patch(
                            "number_compiler.sequences.double_reverse."
                            "reflected_boundary_return.solve_relative_rails",
                            side_effect=_ambiguous_parity,
                        ),
                        _refusal("parity support splits at phase 0"),
                    ):
                        parent.prepare_child_cut_1140()
                with _refusal("relative digit support splits at phase 90"):
                    parent.prepare_child_cut_1140(context=10)
                with _refusal("budget"):
                    parent.prepare_child_cut_1140(max_states=_PERIOD)
                assert (ledger.nodes, ledger.entries) == after_parent
                child = parent.prepare_child_cut_1140()
                assert (child.checked_states, child.checked_edges) == (25059, 250590)
                assert child.projection_work == (973, 1728, 1728)
            with _refusal("closed"):
                parent.prepare_child_cut_1140()

        # The child can release the checked parent tables before serving reads.
        with (
            child,
            patch.object(
                DoubleReverseTerm,
                "issued_symbols",
                side_effect=AssertionError("reopened collar"),
            ),
            patch.object(
                DoubleReverseTerm,
                "prepare_endpoint",
                side_effect=AssertionError("replayed source"),
            ),
        ):
            _compare(child, literal)
            with _refusal("target"):
                child.read(_ANCHOR - 1)
            with _refusal("state"):
                child.read(10**12)
            with _refusal("not issued"):
                replace(child)
        assert (ledger.nodes, ledger.entries) == before
        with _refusal("closed"):
            child.read(_ANCHOR)


def _earlier_anchor() -> None:
    control = _ANCHOR - 1
    literal = _literal_rows(control, control + _PERIOD + 1)
    assert literal[control][1] != literal[control + _PERIOD][1]
    with DoubleReverseTerm(
        1, control, max_steps=control, max_state_bits=_STATE_BITS
    ) as term:
        term.prepare_endpoint()
        ledger = term.resource_ledger
        before = ledger.nodes, ledger.entries
        with prepare_parent_cut_1139(term) as parent, _refusal("split"):
            parent.prepare_child_cut_1140()
        assert (ledger.nodes, ledger.entries) == before


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "native":
        os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "1"
        os.environ["NUMBER_COMPILER_ENABLE_REV10_DENSE"] = "1"
    if len(sys.argv) > 2 and sys.argv[2] == "earlier-anchor":
        _earlier_anchor()
    else:
        _selected_source(mode)

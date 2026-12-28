"""Finite two-phase return checks do not depend on a reversal family."""

import pytest

from number_compiler.arithmetic.automata.bounded_return import (
    ReturnMiterLaw,
    check_suffix_return,
    select_suffix_return,
    validate_suffix_inlet,
)
from number_compiler.resources.ledger import ResourceLedger


def _phase(digit: int) -> int | None:
    if digit == 1:
        return 1
    if digit == 2:
        return 0
    return None


def _transition(_source: bytes, phase: int, width: int) -> bytes:
    return bytes((2 if phase else 1,)) + bytes(width - 1)


def test_two_phase_return_and_law_binding() -> None:
    law = ReturnMiterLaw(b"toy-v1\0", 2, (0, 2), _phase, _transition)
    foreign = ReturnMiterLaw(b"other-v1\0", 2, (0, 2), _phase, _transition)
    source = bytes((1, 0, 0, 0))
    ledger = ResourceLedger()
    checked = check_suffix_return(
        ledger,
        source,
        period=4,
        demand=3,
        max_states=4,
        max_edges=8,
        max_passes=2,
        max_cells=100,
        law=law,
    )
    assert checked.passes == 1 and checked.edges == 2
    selected = select_suffix_return(
        ledger, source, checked, offset=2, max_cells=100, law=law
    )
    assert selected.current == bytes((2, 0, 0))
    assert selected.previous == source[:3]
    with pytest.raises(ValueError, match="binding mismatch"):
        validate_suffix_inlet(source, checked, law=foreign)
    with pytest.raises(ValueError, match="binding mismatch"):
        validate_suffix_inlet(bytes((1, 0, 0, 1)), checked, law=law)


def test_malformed_transition_refuses_and_reports_spent_work() -> None:
    law = ReturnMiterLaw(b"short-v1\0", 2, (0, 2), _phase, lambda _s, _p, _w: b"")
    ledger = ResourceLedger()
    reported: list[tuple[int, int, int]] = []
    with pytest.raises(ValueError, match="invalid extent"):
        check_suffix_return(
            ledger,
            bytes((1, 0, 0, 0)),
            period=4,
            demand=3,
            max_states=4,
            max_edges=8,
            max_passes=2,
            max_cells=100,
            law=law,
            on_work=lambda edges, transfers, cells: reported.append(
                (edges, transfers, cells)
            ),
        )
    assert reported == [(0, 1, 9)]
    assert ledger.nodes == ledger.entries == 0

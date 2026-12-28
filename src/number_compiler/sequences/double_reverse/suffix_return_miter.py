"""Decimal C0 inlet and transition for the shared finite return checker."""

from collections.abc import Callable

from number_compiler.arithmetic.automata.bounded_return import (
    ReturnMiterLaw,
    SuffixReturnCheck,
    SuffixReturnSelection,
)
from number_compiler.arithmetic.automata.bounded_return import (
    check_suffix_return as _check_return,
)
from number_compiler.arithmetic.automata.bounded_return import (
    select_suffix_return as _select_return,
)
from number_compiler.arithmetic.automata.bounded_return import (
    validate_suffix_inlet as _validate_inlet,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture


def _c0_phase(digit: int) -> int | None:
    return int(digit < 5) if 0 < digit < 10 else None


_C0_RETURN = ReturnMiterLaw(
    b"double-reverse-suffix-return-v1\0", 9, (0, 5), _c0_phase, two_tick_aperture
)


def check_suffix_return(
    ledger: ResourceLedger,
    inlet: bytes,
    *,
    period: int,
    demand: int,
    max_states: int,
    max_edges: int,
    max_passes: int,
    max_cells: int,
    capture_offset: int | None = None,
    on_work: Callable[[int, int, int], None] | None = None,
) -> SuffixReturnCheck:
    """Check the C0 return using its authenticated caller's decimal inlet."""
    return _check_return(
        ledger,
        inlet,
        period=period,
        demand=demand,
        max_states=max_states,
        max_edges=max_edges,
        max_passes=max_passes,
        max_cells=max_cells,
        capture_offset=capture_offset,
        on_work=on_work,
        law=_C0_RETURN,
    )


def validate_suffix_inlet(inlet: bytes, checked: SuffixReturnCheck) -> None:
    """Check that a receipt belongs to this decimal C0 inlet."""
    _validate_inlet(inlet, checked, law=_C0_RETURN)


def select_suffix_return(
    ledger: ResourceLedger,
    inlet: bytes,
    checked: SuffixReturnCheck,
    *,
    offset: int,
    max_cells: int,
    on_work: Callable[[int, int, int], None] | None = None,
) -> SuffixReturnSelection:
    """Select a C0 projection from the checked return."""
    return _select_return(
        ledger,
        inlet,
        checked,
        offset=offset,
        max_cells=max_cells,
        on_work=on_work,
        law=_C0_RETURN,
    )

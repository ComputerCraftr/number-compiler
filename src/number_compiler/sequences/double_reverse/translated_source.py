"""Source-issued translating strips with exact physical boundary alignment."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.reflected_translation import (
    analyze_translating_strip,
    translated_source_range,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.sequences.double_reverse.stencil_moore import DIGIT_STENCIL_MOORE
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    edge_phase,
    growth_ports,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_types import (
    PointedDigitStencil,
)

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def admit_source_strip(term: DoubleReverseTerm) -> None:
    """Issue a source-bound translation certificate, including grammar seams."""
    digits = term.source_digits
    if (
        term.generation < 16
        or term.generation % 2
        or len(digits) <= term.generation + 12
    ):
        return
    phase = edge_phase((digits[-1], digits[-2]), (digits[1], digits[0]))
    if phase is None:
        return
    try:
        result = analyze_translating_strip(
            term._arena,
            term._source.root,
            2,
            3,
            len(digits) - 3,
            term._ledger,
            term._scratch_owner,
        )
    except BlockContextBudgetExceeded:
        term._ledger.bump("reflected_strip_guard_budget_refusals")
        return
    if result.translates:
        object.__setattr__(term._source, "translating_phase", phase)
    elif result.first_bad is not None and result.last_bad is not None:
        from .defect_source import issue_defect_edge

        receipt = issue_defect_edge(
            term, phase, result.first_bad + 3, result.last_bad + 3
        )
        if receipt is not None:
            object.__setattr__(term._source, "defect_edge", receipt)


def translated_stencil(
    term: DoubleReverseTerm, position: int
) -> PointedDigitStencil | None:
    """Read an interior demanded digit while the certified causal cone fits."""
    phase = term._source.translating_phase
    if phase is None:
        receipt = term._source.defect_edge
        if receipt is None:
            return None
        phase, low, width, pair = receipt
        if position not in (low, low + 1):
            return None
        digit = pair % 10 if position == low else pair // 10
        term._ledger.bump("reflected_strip_defect_hits")
        return PointedDigitStencil(
            term._adapter.temporal_hashlife.scoped_handle(term._source.root),
            term.generation // 2,
            phase,
            (phase + term.generation) % 4,
            width,
            width - position - 1,
            digit,
            int(digit >= 5),
            digit % 5,
            DIGIT_STENCIL_MOORE["joint"].classes[digit],
        )
    half = term.generation // 2
    source_width = len(term.source_digits)
    left, right = growth_ports(phase, half)
    width = source_width + left + right
    chart = source_width + right - 1 - position
    source_index = chart + half
    if (
        chart - half < 4
        or source_index >= source_width - 4
        or term._adapter.width_bits(width) > term.max_state_bits
    ):
        return None
    digit = term.source_digits[source_width - 1 - source_index]
    term._ledger.bump("reflected_strip_digit_hits")
    return PointedDigitStencil(
        term._adapter.temporal_hashlife.scoped_handle(term._source.root),
        half,
        phase,
        (phase + 2 * half) % 4,
        width,
        width - position - 1,
        digit,
        int(digit >= 5),
        digit % 5,
        DIGIT_STENCIL_MOORE["joint"].classes[digit],
    )


def translated_band(
    term: DoubleReverseTerm, start: int, count: int
) -> tuple[int, ...] | None:
    """Read a whole LSD window before any source child or output row."""
    phase = term._source.translating_phase
    if phase is None:
        return None
    half = term.generation // 2
    source_width = len(term.source_digits)
    left, right = growth_ports(phase, half)
    if term._adapter.width_bits(source_width + left + right) > term.max_state_bits:
        return None
    chart = source_width + right - 1 - start
    interval = translated_source_range(
        chart - count + 1, chart, half, 4, source_width - 4
    )
    if interval is None:
        return None
    # Validate the live owner before reading the corresponding source tuple.
    term._adapter.temporal_hashlife.scoped_handle(term._source.root)
    lo, hi = interval
    term._ledger.bump("reflected_strip_band_hits")
    term._ledger.bump("reflected_strip_band_digits", count)
    return term.source_digits[source_width - hi : source_width - lo]


def read_digit_band(term: DoubleReverseTerm, start: int, count: int) -> tuple[int, ...]:
    """Return the requested physical digits in units-first order."""
    start = require_integer(start, "digit coordinate", 0)
    count = require_integer(count, "digit band width", 1, term.max_state_bits)
    term.validate_source_binding()
    result = translated_band(term, start, count)
    if result is not None:
        return result
    return tuple(term.digit(start + offset) for offset in range(count))

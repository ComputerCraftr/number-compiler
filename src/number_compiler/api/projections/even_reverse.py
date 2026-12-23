"""Bounded scalar projection for even-radix reversal families."""

from typing import TYPE_CHECKING

from number_compiler.sequences.even_reverse.core import nth

from number_compiler.api.elementary_payloads import ScalarTermPayload
from number_compiler.api.number_api import ProjectedNumberTerm, ProjectionMetrics
from number_compiler.api.symbolic_terms import SymbolicExpression

if TYPE_CHECKING:
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import (
        ThreeReverseSixTermQuery,
        TwoReverseFourteenTermQuery,
        TwoReverseSixTermQuery,
    )


def project(
    compiler: "NumberCompiler",
    query: "TwoReverseSixTermQuery | ThreeReverseSixTermQuery | TwoReverseFourteenTermQuery",
) -> ProjectedNumberTerm:
    """Publish only the exact result after the bounded recurrence completes."""
    del compiler
    value = nth(
        query.seed,
        query.index,
        query.radix,
        query.multiplier,
        max_steps=query.max_steps,
        max_bits=query.max_state_bits,
    )
    symbolic = SymbolicExpression(
        literal=f"{query.family}(seed={query.seed})[{query.index}]"
    )
    return ProjectedNumberTerm(
        query.family,
        query.index,
        query.seed,
        query.radix,
        symbolic,
        ScalarTermPayload(value),
        ProjectionMetrics(
            query.family, query.index, 1, max(1, value.bit_length()), None
        ),
    )

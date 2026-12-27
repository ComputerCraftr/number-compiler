"""Bounded symbolic source projection for forward elementary rules."""

from typing import TYPE_CHECKING

from number_compiler.api.elementary_payloads import LucasWordPayload
from number_compiler.api.number_api import ProjectedNumberTerm, ProjectionMetrics
from number_compiler.api.symbolic_terms import SymbolicExpression

if TYPE_CHECKING:
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import Rule60TermQuery, Rule90TermQuery


def project_lucas_word(
    _compiler: "NumberCompiler", query: "Rule60TermQuery | Rule90TermQuery"
) -> ProjectedNumberTerm:
    payload = LucasWordPayload(query.index, query.spacing)
    return ProjectedNumberTerm(
        query.family,
        query.index,
        None,
        2,
        SymbolicExpression(query.family, query.index),
        payload,
        ProjectionMetrics(
            query.family,
            query.index,
            1,
            max(1, query.index.bit_length()),
            payload.estimated_bit_length,
        ),
    )

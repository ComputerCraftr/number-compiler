"""Public projection of XOR with an octal reversal."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.api.number_api import ProjectedNumberTerm, ProjectionMetrics
from number_compiler.api.reverse_payloads import XorRev8TermPayload
from number_compiler.api.symbolic_terms import SymbolicExpression

if TYPE_CHECKING:
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import Xor2Rev8TermQuery, Xor3Rev8TermQuery


def project(
    compiler: NumberCompiler, query: Xor2Rev8TermQuery | Xor3Rev8TermQuery
) -> ProjectedNumberTerm:
    from number_compiler.sequences.xor_rev8.term import XorRev8Term

    term = compiler.powered_term(
        query,
        XorRev8Term,
        lambda: XorRev8Term(
            query, compiler.max_context_nodes, compiler.max_cache_entries
        ),
        lambda owner: (
            owner.query == query
            and owner.resource_ledger.max_nodes == compiler.max_context_nodes
            and owner.resource_ledger.max_cache_entries == compiler.max_cache_entries
        ),
    )
    family = query.family
    return ProjectedNumberTerm(
        family,
        query.index,
        query.seed,
        8,
        SymbolicExpression(family, query.index, query.seed, 8),
        XorRev8TermPayload(term),
        ProjectionMetrics(
            family,
            query.index,
            1,
            query.seed.bit_length() + query.index.bit_length(),
            None,
        ),
    )

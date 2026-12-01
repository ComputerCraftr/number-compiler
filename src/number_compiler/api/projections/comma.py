"""Projection adapter for the certified A367620 comma sequence."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.api.comma_term import CommaTermPayload
from number_compiler.api.number_api import ProjectedNumberTerm, ProjectionMetrics
from number_compiler.api.symbolic_terms import SymbolicExpression
from number_compiler.arithmetic.contracts.family_identity import FamilyId

if TYPE_CHECKING:
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import CommaTermQuery


def project(compiler: NumberCompiler, query: CommaTermQuery) -> ProjectedNumberTerm:
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
    from number_compiler.sequences.comma.source_cycle_store import SOURCE_CYCLE_CONTRACT

    context_nodes = (
        query.max_comma_states
        if compiler.max_context_nodes is None
        else min(query.max_comma_states, compiler.max_context_nodes)
    )
    cache_entries = (
        query.max_comma_states
        if compiler.max_cache_entries is None
        else min(query.max_comma_states, compiler.max_cache_entries)
    )

    def valid(owner: RankFreeCommaTerm) -> bool:
        return (
            owner.index == query.index
            and owner.cache_generation_matches()
            and owner.max_states == query.max_comma_states
            and owner.max_work == query.max_comma_work
            and owner.shared_cache is compiler.shared_cache
            and owner.ledger.max_nodes == context_nodes
            and owner.ledger.max_cache_entries == cache_entries
        )

    term = compiler.powered_term(
        (query, SOURCE_CYCLE_CONTRACT),
        RankFreeCommaTerm,
        lambda: RankFreeCommaTerm(
            query.index,
            max_states=query.max_comma_states,
            max_work=query.max_comma_work,
            shared_cache=compiler.shared_cache,
            max_context_nodes=compiler.max_context_nodes,
            max_cache_entries=compiler.max_cache_entries,
        ),
        valid,
    )
    return ProjectedNumberTerm(
        FamilyId.A367620,
        query.index,
        20,
        10,
        SymbolicExpression(FamilyId.A367620, query.index),
        CommaTermPayload(term),
        ProjectionMetrics(
            FamilyId.A367620,
            query.index,
            None,
            None,
            1,
            query.index.bit_length() + 5,
            None,
        ),
    )

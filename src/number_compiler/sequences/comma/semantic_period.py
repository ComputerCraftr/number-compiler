"""Budgeted exact period of an already-issued Comma control word."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.word_period import primitive_period
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import comma as _comma_keys

if TYPE_CHECKING:
    from number_compiler.sequences.comma.semantic_continuation import SemanticAction


def minimal_period(
    actions: tuple[SemanticAction, ...], ledger: ResourceLedger, scratch_owner: int
) -> int:
    """Keep exact tiling and charge the temporary Z workspace and comparisons."""
    if not actions:
        raise AssertionError("comma semantic action period normalization failed")
    with ledger.reservation(scratch_owner, nodes=len(actions)):
        period, comparisons = primitive_period(actions)
    ledger.bump(_comma_keys.COMMA_SEMANTIC_PERIOD_COMPARISONS, comparisons)
    return period

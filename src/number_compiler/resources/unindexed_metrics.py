"""Measured metrics available from an unindexed source-owner ledger."""

from dataclasses import dataclass

from number_compiler.resources.metric_records import LedgerMetrics


@dataclass(frozen=True, slots=True, kw_only=True)
class UnindexedMetrics(LedgerMetrics):
    """Per-owner counts with no implied tile-index observations."""

    point_queries: int = 0
    retained_execution_nodes: int = 0
    compiler_retained_execution_nodes: int = 0
    query_retained_execution_nodes: int = 0
    compiler_retained_cache_entries: int = 0
    query_retained_cache_entries: int = 0
    source_index_cache_entries: int = 0
    retained_cache_entries: int = 0
    budgeted_cache_entries: int = 0
    retained_cache_accounting_delta: int = 0
    total_hashlife_retained_entries: int = 0
    direct_powered_point_queries: int = 0

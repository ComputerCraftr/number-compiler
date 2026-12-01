"""Demanded metric view; importing a term does not construct this schema."""

from dataclasses import dataclass

from number_compiler.resources.metric_records import LedgerMetrics


@dataclass(frozen=True, slots=True)
class ReverseAddPowerMetrics(LedgerMetrics):
    seed: int
    base: int
    generation: int
    operator_nodes: int
    compose_operations: int
    syntax_depth_bound: int
    descriptor_bits: int
    point_queries: int
    retained_execution_nodes: int
    direct_powered_point_queries: int = 0
    retained_cache_entries: int = 0
    retained_cache_accounting_delta: int = 0
    total_hashlife_retained_entries: int = 0
    compiler_retained_execution_nodes: int = 0
    query_retained_execution_nodes: int = 0
    compiler_retained_cache_entries: int = 0
    query_retained_cache_entries: int = 0
    budgeted_cache_entries: int = 0
    source_index_cache_entries: int = 0

    @property
    def hashlife_cache_entries(self) -> int:
        return self.resource_ledger_entries

    @property
    def execution_state_nodes(self) -> int:
        return self.resource_ledger_nodes

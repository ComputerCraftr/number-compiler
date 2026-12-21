"""Work measured by the bounded native reversal actions."""

from typing import Final

Q19_PHASE_GRAMMAR_EXPORT_WORK: Final = "reverse_q19_native_guard_grammar_export_work"
Q19_PHASE_WORK: Final = {
    name: "reverse_q19_native_guard_" + name
    for name in (
        "source_reads",
        "summary_joins",
        "phase_windows",
        "fused_births",
        "fused_diagonals",
        "contracted_columns",
        "grammar_nodes",
        "grammar_appends",
    )
}

NATIVE_DIAGONAL_TILES: Final = "native_diagonal_tiles"
NATIVE_DIAGONAL_FRINGE_GATES: Final = "native_diagonal_fringe_gates"
NATIVE_DIAGONAL_TABLE_ENTRIES: Final = "native_diagonal_table_entries"
NATIVE_DIAGONAL_TABLE_BYTES: Final = "native_diagonal_table_bytes"
NATIVE_DENSE_WORD_UPDATES: Final = "native_dense_word_updates"
NATIVE_DENSE_ENDPOINTS: Final = "native_dense_endpoints"
NATIVE_DENSE_FRONT_COLUMNS: Final = "native_dense_front_columns"
NATIVE_DENSE_FRONT_PROBES: Final = "native_dense_front_probes"
NATIVE_DENSE_TRAIN_COLUMNS: Final = "native_dense_train_columns"
NATIVE_DENSE_TRAIN_SKIPPED_WORDS: Final = "native_dense_train_skipped_words"
NATIVE_DENSE_TRAIN_READY_LOOKUPS: Final = "native_dense_train_ready_lookups"
NATIVE_PAIR_STATES: Final = "native_pair_states"
NATIVE_PAIR_BIRTHS: Final = "native_pair_births"
NATIVE_PAIR_BANDS: Final = "native_pair_bands"
NATIVE_PAIR_JOINS: Final = "native_pair_joins"
NATIVE_PAIR_PULLS: Final = "native_pair_pulls"
NATIVE_PAIR_TABLE_PEAK_BYTES: Final = "native_pair_table_peak_bytes"
NATIVE_PAIR_HINGE_CELLS: Final = "native_pair_hinge_cells"
NATIVE_PAIR_JOINT_BANDS: Final = "native_pair_joint_bands"
NATIVE_PAIR_JOINT_COLUMNS: Final = "native_pair_joint_columns"
NATIVE_PAIR_JOINT_PROBES: Final = "native_pair_joint_probes"
NATIVE_PAIR_JOINT_COLLAR_CELLS: Final = "native_pair_joint_collar_cells"
NATIVE_PAIR_JOINT_CLOCK_13: Final = "native_pair_joint_clock_13"
NATIVE_PAIR_JOINT_CLOCK_7: Final = "native_pair_joint_clock_7"
NATIVE_PAIR_JOINT_CLOCK_TWO_BIRTHS: Final = "native_pair_joint_clock_two_births"

NATIVE_PAIR_JOINT_CLOCK_ONE_BIRTH: Final = "native_pair_joint_clock_one_birth"

NATIVE_PAIR_BANK_PROBES: Final = "native_pair_bank_probes"
NATIVE_PAIR_BANK_BUILDS: Final = "native_pair_bank_builds"
NATIVE_PAIR_BANK_ROW_COMPARES: Final = "native_pair_bank_row_compares"
NATIVE_PAIR_BANK_SLOTS: Final = "native_pair_bank_slots"

NATIVE_PAIR_TILE_ATTEMPTS: Final = "native_pair_tile_attempts"
NATIVE_PAIR_TILE_ACTIONS: Final = "native_pair_tile_actions"
NATIVE_PAIR_TILE_CORES: Final = "native_pair_tile_cores"
NATIVE_PAIR_TILE_REFUSALS: Final = "native_pair_tile_refusals"
NATIVE_PAIR_TILE_CONVERTED_PAIRS: Final = "native_pair_tile_converted_pairs"
NATIVE_PAIR_TILE_PEAK_BYTES: Final = "native_pair_tile_peak_bytes"
NATIVE_PAIR_TILE_EDGE_CLOCKS: Final = "native_pair_tile_edge_clocks"

NATIVE_MACRO_HITS: Final = "native_macro_hits"
NATIVE_MACRO_JOINS: Final = "native_macro_joins"
NATIVE_MACRO_LEAVES: Final = "native_macro_leaves"
NATIVE_MACRO_SKIPPED: Final = "native_macro_skipped"
NATIVE_MACRO_NODES: Final = "native_macro_nodes"
NATIVE_MACRO_ACTIONS: Final = "native_macro_actions"
NATIVE_MACRO_BANDS: Final = "native_macro_bands"
NATIVE_MACRO_REFUSALS: Final = "native_macro_refusals"
NATIVE_MACRO_BYTES: Final = "native_macro_bytes"
NATIVE_MACRO_RECLAIMS: Final = "native_macro_reclaims"
NATIVE_MACRO_HIT_WORDS: Final = "native_macro_hit_words"
NATIVE_CARTIER_STATES: Final = "native_cartier_states"
NATIVE_CARTIER_CELLS: Final = "native_cartier_cells"
NATIVE_CARTIER_REGIONS: Final = "native_cartier_regions"
NATIVE_CARTIER_DIGITS: Final = "native_cartier_digits"
NATIVE_CARTIER_PORT_BUILDS: Final = "native_cartier_port_builds"
NATIVE_CARTIER_BAND_WORDS: Final = "native_cartier_band_words"

NATIVE_PAIR_FRONTIER_PROBES: Final = "native_pair_frontier_probes"
NATIVE_PAIR_FRONTIER_STEPS: Final = "native_pair_frontier_steps"
NATIVE_PAIR_FRONTIER_HITS: Final = "native_pair_frontier_hits"
NATIVE_PAIR_FRONTIER_JOINS: Final = "native_pair_frontier_joins"
NATIVE_PAIR_FRONTIER_LEAVES: Final = "native_pair_frontier_leaves"
NATIVE_PAIR_FRONTIER_SKIPPED_COLUMNS: Final = "native_pair_frontier_skipped_columns"
NATIVE_PAIR_FRONTIER_NODES: Final = "native_pair_frontier_nodes"
NATIVE_PAIR_FRONTIER_ADMISSION_COLUMNS: Final = "native_pair_frontier_admission_columns"
NATIVE_PAIR_FRONTIER_PEAK_BYTES: Final = "native_pair_frontier_peak_bytes"
NATIVE_PAIR_FRONTIER_RECLAIMS: Final = "native_pair_frontier_reclaims"
NATIVE_PAIR_TILE_MACRO_SPANS: Final = "native_pair_tile_macro_spans"
NATIVE_PAIR_TILE_MACRO_CORES: Final = "native_pair_tile_macro_cores"
NATIVE_PAIR_TILE_MACRO_SOURCE_WORDS: Final = "native_pair_tile_macro_source_words"
NATIVE_PAIR_FRONTIER_MARKER_RUNS: Final = "native_pair_frontier_marker_runs"
NATIVE_PAIR_TILE_MARKER_SPANS: Final = "native_pair_tile_marker_spans"
NATIVE_PAIR_TILE_MARKER_CORES: Final = "native_pair_tile_marker_cores"

NATIVE_PAIR_TILE_EIGHT_ACTIONS: Final = "native_pair_tile_eight_actions"
NATIVE_PAIR_TILE_SIXTEEN_ACTIONS: Final = "native_pair_tile_sixteen_actions"
NATIVE_PAIR_TILE_SIXTEEN_HITS: Final = "native_pair_tile_sixteen_hits"
NATIVE_PAIR_TILE_DEEP_REFUSALS: Final = "native_pair_tile_deep_refusals"

NATIVE_SPATIAL_ROOTS: Final = "native_spatial_roots"

NATIVE_SPATIAL_ROOT_HITS: Final = "native_spatial_root_hits"

NATIVE_SPATIAL_HITS: Final = "native_spatial_hits"

NATIVE_SPATIAL_JOINS: Final = "native_spatial_joins"

NATIVE_SPATIAL_LEAVES: Final = "native_spatial_leaves"

NATIVE_SPATIAL_OWNERS: Final = "native_spatial_owners"

NATIVE_SPATIAL_ALIASES: Final = "native_spatial_aliases"

NATIVE_SPATIAL_REFUSALS: Final = "native_spatial_refusals"

NATIVE_SPATIAL_BYTES: Final = "native_spatial_bytes"

NATIVE_MACRO_COMMITTED_BLOCKS: Final = "native_macro_committed_blocks"
NATIVE_MACRO_RESUMED_BLOCKS: Final = "native_macro_resumed_blocks"
NATIVE_MACRO_NUMERIC_MATERIALIZATIONS: Final = "native_macro_numeric_materializations"
NATIVE_MACRO_TEXT_PUBLICATIONS: Final = "native_macro_text_publications"

NATIVE_ZERO_STRIP_ACTIONS: Final = "native_zero_strip_actions"

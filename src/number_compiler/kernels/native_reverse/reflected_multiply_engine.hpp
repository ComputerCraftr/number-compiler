#ifndef NUMBER_COMPILER_NATIVE_REVERSE_REFLECTED_MULTIPLY_ENGINE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_REFLECTED_MULTIPLY_ENGINE_HPP
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
namespace reflected_multiply {
// Bounded circular interior only, with caller-demanded ordered port bytes.
// This is not a finite-source, exterior seam, or future-return certificate.
struct PackedEvenHBatch {
    std::string cells;
    std::string ports;
};
PackedEvenHBatch packed_even_h_batch(std::string_view cells, int radix,
                                     int multiplier, std::size_t steps,
                                     std::size_t max_port_events);
// Bounded finite source chart: both exterior cells are literal zero.
// The caller owns physical width/bit admission and source refinement.
struct FiniteEvenHBatch {
    std::string cells;
    std::size_t completed;
};
constexpr std::size_t default_finite_h_cells = 32;
FiniteEvenHBatch
finite_even_h_batch(std::string_view source, int radix, int multiplier,
                    std::size_t pairs,
                    std::size_t max_cells = default_finite_h_cells);
struct ClippedReflectedResult {
    std::string current, previous;
    unsigned units = 0, previous_units = 0;
    std::uint64_t cells = 0, tiles = 0, faces = 0;
};

// Requires a source-authenticated and successor-closed even C0 inlet.
ClippedReflectedResult clipped_reflected(std::string_view packed,
                                         std::size_t offset, int start,
                                         std::uint64_t cap);
// Packed east and north ranks from authenticated diagonal boundary ports.
struct SquareRequest {
    int side;
    int multiplier;
    int phase;
    int west;
    int south;
};
std::uint32_t packed_square_response(SquareRequest request);
struct SpatialWork {
    std::uint64_t roots = 0, root_hits = 0, hits = 0, joins = 0, leaves = 0,
                  owners = 0, aliases = 0, refusals = 0, bytes = 0;
};
struct Stats {
    std::uint64_t tiles = 0, fringe_cells = 0, fringe_gates = 0, rows = 0,
                  word_updates = 0, table_entries = 0, table_bytes = 0,
                  table_aux_bytes = 0, front_columns = 0, front_probes = 0,
                  train_columns = 0, train_words_skipped = 0,
                  train_ready_lookups = 0;
    std::uint64_t macro_hits = 0, macro_joins = 0, macro_leaves = 0,
                  macro_skipped = 0, macro_nodes = 0, macro_actions = 0,
                  macro_bands = 0, macro_refusals = 0, macro_bytes = 0,
                  macro_reclaims = 0, macro_hit_words = 0, cartier_states = 0,
                  cartier_cells = 0, cartier_regions = 0, cartier_digits = 0,
                  cartier_port_builds = 0, cartier_band_words = 0;
    std::uint64_t macro_committed_blocks = 0, macro_resumed_blocks = 0,
                  macro_numeric_materializations = 0,
                  macro_text_publications = 0;
    std::uint64_t zero_strip_actions = 0;
    SpatialWork spatial;
    double setup_ms = 0, eval_ms = 0;
};
struct Result {
    std::string digits;
    std::string engine;
    Stats stats;
    double total_ms = 0;
};
// Computes F_m^n(seed), F_m(x)=m*decimal_reverse(x), m=2 or 5.
// An explicit diagonal engine never falls back to chronological rows.
Result nth(std::string seed, int multiplier, std::int64_t steps,
           std::string_view requested = "diagonal", int side = 4);
// Receiver on the very same source-checked Cartier plan used by nth().
// Coordinates are LSD-first in the zero-trimmed raw Laurent chart, NOT
// physical output positions. A joint label is (digit, left, right, emitted),
// left=m*a_left+b_self, right=m*a_self+b_right. The allowed mask is indexed
// by (digit*m*m+left)*m*m+right. Zero first-hit means no mismatch in horizon.
struct GuardedBandResult {
    int digit, left, right, emitted;
    std::uint64_t possible, unavoidable;
    std::size_t classes, order;
    Stats stats;
};
std::optional<GuardedBandResult>
guarded_cartier_band(std::string seed, int multiplier, std::uint64_t pairs,
                     std::size_t raw_point, std::string_view allowed);
} // namespace reflected_multiply

#endif

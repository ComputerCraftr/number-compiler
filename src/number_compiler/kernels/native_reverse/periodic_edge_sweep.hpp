#ifndef NUMBER_COMPILER_PERIODIC_EDGE_SWEEP_HPP
#define NUMBER_COMPILER_PERIODIC_EDGE_SWEEP_HPP

#include "packed_even_h.hpp"
#include <cstddef>
#include <cstdint>

namespace periodic_edge_sweep {
constexpr int kRadix = 10;
inline std::uint8_t cell(unsigned previous, unsigned current,
                         unsigned multiplier) {
    return reflected_multiply::packed_even_h::pair(
               {
                   static_cast<int>(previous),
                   static_cast<int>(current),
                   kRadix,
                   static_cast<int>(multiplier),
               })
        .cell;
}

struct SweepGeometry {
    std::size_t begin;
    std::size_t size;
    unsigned inlet;
    unsigned multiplier;
};

template <typename Cells>
inline void sweep_with_inlet(Cells &cells, const SweepGeometry &geometry) {
    for (auto index = geometry.size; index > 0; --index) {
        const auto position = geometry.begin + index - 1;
        cells[position] =
            cell(index == 1 ? geometry.inlet : cells[position - 1],
                 cells[position], geometry.multiplier);
    }
}

template <typename Cells>
inline void sweep(Cells &cells, std::size_t size, unsigned multiplier) {
    sweep_with_inlet(cells, {0, size, 0, multiplier});
}
} // namespace periodic_edge_sweep
#endif

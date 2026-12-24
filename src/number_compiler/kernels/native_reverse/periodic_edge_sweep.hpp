#ifndef NUMBER_COMPILER_PERIODIC_EDGE_SWEEP_HPP
#define NUMBER_COMPILER_PERIODIC_EDGE_SWEEP_HPP

#include "packed_even_h.hpp"
#include <cstddef>
#include <cstdint>

namespace periodic_edge_sweep {
inline std::uint8_t cell(unsigned previous, unsigned current,
                         unsigned multiplier) {
    return reflected_multiply::packed_even_h::pair(
               static_cast<int>(previous), static_cast<int>(current), 10,
               static_cast<int>(multiplier))
        .cell;
}

template <typename Cells>
inline void sweep(Cells &cells, std::size_t size, unsigned multiplier) {
    for (auto index = size; index > 0; --index) {
        const auto position = index - 1;
        cells[position] = cell(position == 0 ? 0 : cells[position - 1],
                               cells[position], multiplier);
    }
}
} // namespace periodic_edge_sweep
#endif

#ifndef NUMBER_COMPILER_REV10_PERIODIC_MEMO_HPP
#define NUMBER_COMPILER_REV10_PERIODIC_MEMO_HPP

#include "../native_common/hash_mix.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>

namespace reflected_multiply::dense::macro_detail {
struct Refused : std::exception {};
using Id = std::uint32_t;
struct MixInput {
    std::size_t hash;
    std::uint64_t value;
};
inline std::size_t mix(MixInput input) {
    const auto [hash, value] = input;
    constexpr unsigned golden_ratio = 0x9e3779b9U;
    constexpr unsigned hash_shift = 6U;
    const auto mixed = number_compiler::native::mix64(value);
    return hash ^ (static_cast<std::size_t>(mixed) + golden_ratio +
                   (hash << hash_shift) + (hash >> 2U));
}

// Exact width and normalized phase select one periodic source word. The
// bounded table keeps deleted reservations as tombstones so a rolled-back
// recursive join cannot disconnect a colliding, previously published key.
class RegionWordMemo {
    struct Slot {
        std::size_t width = 0;
        std::size_t phase = 0;
        Id value = 0;
        std::uint8_t state = 0; // 0 empty, 1 live, 2 deleted
    };
    static constexpr std::size_t capacity = 512;
    std::array<Slot, capacity> slots_{};
    std::size_t size_ = 0;

    std::size_t index(std::size_t width, std::size_t phase) const {
        auto slot = mix({mix({0, width}), phase}) % capacity;
        std::size_t deleted = capacity;
        for (std::size_t count = 0; count < capacity; ++count) {
            const auto &candidate = slots_[slot];
            if (candidate.state == 0) {
                return deleted == capacity ? slot : deleted;
            }
            if (candidate.state == 1 && candidate.width == width &&
                candidate.phase == phase) {
                return slot;
            }
            if (candidate.state == 2 && deleted == capacity) {
                deleted = slot;
            }
            slot = (slot + 1) % capacity;
        }
        return deleted;
    }

  public:
    std::size_t size() const { return size_; }
    Id *find(std::size_t width, std::size_t phase) {
        const auto slot = index(width, phase);
        if (slot == capacity || slots_[slot].state != 1) {
            return nullptr;
        }
        return &slots_[slot].value;
    }
    void emplace(std::size_t width, std::size_t phase, Id value) {
        const auto slot = index(width, phase);
        if (slot == capacity) {
            throw Refused{};
        }
        if (slots_[slot].state != 1) {
            slots_[slot] = {width, phase, value, 1};
            ++size_;
        }
    }
    void erase(std::size_t width, std::size_t phase) {
        const auto slot = index(width, phase);
        if (slot != capacity && slots_[slot].state == 1) {
            slots_[slot].state = 2;
            --size_;
        }
    }
};

} // namespace reflected_multiply::dense::macro_detail

#endif

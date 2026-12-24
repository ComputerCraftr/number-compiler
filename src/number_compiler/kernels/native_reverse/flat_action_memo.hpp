#ifndef NUMBER_COMPILER_FLAT_ACTION_MEMO_HPP
#define NUMBER_COMPILER_FLAT_ACTION_MEMO_HPP
#include "rev10_periodic_memo.hpp"
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <system_error>
#include <vector>
namespace reflected_multiply::dense::macro_detail {
// Fixed-capacity exact hash consing. A bucket contains an index into a
// contiguous entry array. Reverse insertion order rollback never creates
// a hole in an older entry's probe chain. No occurrence clock in a key.
template <class K, class V, class Hash> class FlatMemo {
    struct Entry {
        K key;
        V value;
        std::size_t bucket;
    };
    std::vector<Id> buckets_;
    std::vector<Entry> entries_;
    std::size_t limit_;
    std::size_t bucket(const K &key) const {
        auto bucket_index = Hash{}(key) & (buckets_.size() - 1);
        while (buckets_[bucket_index] != 0U &&
               !(entries_[buckets_[bucket_index] - 1].key == key)) {
            bucket_index = (bucket_index + 1) & (buckets_.size() - 1);
        }
        return bucket_index;
    }

  public:
    explicit FlatMemo(std::size_t limit)
        : buckets_(std::bit_ceil(std::max<std::size_t>(2, 2 * limit))),
          limit_(limit) {
        entries_.reserve(limit);
    }
    const V *find(const K &key) const {
        const auto bucket_index = bucket(key);
        return buckets_[bucket_index] != 0U
                   ? &entries_[buckets_[bucket_index] - 1].value
                   : nullptr;
    }
    void emplace(const K &key, const V &value) {
        const auto bucket_index = bucket(key);
        if (buckets_[bucket_index] != 0U) {
            return;
        }
        if (entries_.size() == limit_) {
            throw Refused{};
        }
        entries_.push_back({key, value, bucket_index});
        buckets_[bucket_index] = Id(entries_.size());
    }
    std::size_t size() const { return entries_.size(); }
    std::uint64_t bytes() const {
        return (buckets_.capacity() * sizeof(Id)) +
               (entries_.capacity() * sizeof(Entry));
    }
    void rollback(std::size_t size) {
        while (entries_.size() > size) {
            buckets_[entries_.back().bucket] = 0;
            entries_.pop_back();
        }
    }
    template <class F> void each(F visitor) const {
        for (const auto &entry : entries_) {
            visitor(entry.key, entry.value);
        }
    }
};

// Optional smaller *memory* budget for the native memo. The requested
// duration and source admission are unchanged. Never raise the normal cap.
inline std::size_t memo_limit(std::size_t normal) {
    const char *env_value = std::getenv("NUMBER_COMPILER_REV10_MEMO_CAPACITY");
    if (env_value == nullptr) {
        return normal;
    }
    std::size_t limit = 0;
    const auto *const end =
        env_value + std::char_traits<char>::length(env_value);
    const auto parsed = std::from_chars(env_value, end, limit);
    if (parsed.ec != std::errc{} || parsed.ptr != end || (limit == 0U)) {
        throw std::invalid_argument("invalid rev10 memo capacity");
    }
    return std::min(normal, limit);
}

} // namespace reflected_multiply::dense::macro_detail
#endif

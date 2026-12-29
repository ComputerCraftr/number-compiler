#include "../native_common/module_init.h"
#include "../native_common/unsigned_limbs.hpp"
#include "antihydra_leaf.hpp"
#include "fractional_batch.hpp"
#include "lucas_carry.hpp"
#include "pow5_faces.hpp"
#include "temporal_mod25.hpp"
#ifdef __SIZEOF_INT128__
#include "lucas_separator.hpp"
#include "mahler_range.hpp"
#endif
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif

namespace {
constexpr int pow5_multiplier = 5;
constexpr int settled_suffix_digits = 6;
constexpr int settled_minimum_width = 7;
constexpr int neon_max_width = 9;
constexpr int decimal_radix = 10;
constexpr int max_input_digits = 16;
constexpr int vector_batch_lanes = 16;
constexpr int settled_phase_count = 16;
constexpr int settled_maximum_width = 18;
constexpr int decimal_place_count = 19;
constexpr int spatial_digit_capacity = 20;
constexpr int lucas_stream_depth = 23;
constexpr int modulus_twenty_five = 25;
constexpr int indexed_minimum_width = 28;
constexpr int indexed_maximum_width = 32;
constexpr int spatial_packed_capacity = 48;
constexpr int settled_phase_modulus = 64;
constexpr int lucas_separator_lanes = 64;
constexpr int decimal_pair_radix = 100;
constexpr int carry_pair_radix = 200;
constexpr int successor_table_size = 500;
constexpr int decimal_chunk_radix = 1000;
constexpr int physical_frontier_capacity = 1366;
constexpr int initial_work_charge = 2366;
constexpr int row_count_limit = 4096;
constexpr int settled_suffix_factor = 15625;
constexpr int maximum_tile_work = 1000000;
constexpr int settled_suffix_modulus = 1000000;
constexpr int response_record_bytes = 10;
constexpr unsigned long long settled_source_limit = 999999999999999999ULL;

struct SmallMatrix {
    std::uint16_t a, b, c, d;
};
struct DecimalPlace {
    unsigned value;
};
constexpr SmallMatrix word_action(unsigned value,
                                  DecimalPlace start = {decimal_radix}) {
    unsigned matrix_00 = 1;
    unsigned matrix_01 = 0;
    unsigned matrix_10 = 0;
    unsigned matrix_11 = 1;
    for (unsigned place = start.value; place != 0U; place /= decimal_radix) {
        const unsigned digit = value / place;
        value %= place;
        const unsigned next_a = (matrix_00 * (digit + 1)) + matrix_01;
        const unsigned next_c = (matrix_10 * (digit + 1)) + matrix_11;
        matrix_01 = matrix_00;
        matrix_00 = next_a;
        matrix_11 = matrix_10;
        matrix_10 = next_c;
    }
    return {
        static_cast<std::uint16_t>(matrix_00),
        static_cast<std::uint16_t>(matrix_01),
        static_cast<std::uint16_t>(matrix_10),
        static_cast<std::uint16_t>(matrix_11),
    };
}
constexpr auto make_alphabet() {
    std::array<SmallMatrix, decimal_pair_radix> words{};
    for (unsigned index = 0; index < words.size(); ++index) {
        words[index] = word_action(index);
    }
    return words;
}
constexpr auto alphabet = make_alphabet();

struct MatrixReferences {
    std::uint64_t &matrix_00;
    std::uint64_t &matrix_01;
    std::uint64_t &matrix_10;
    std::uint64_t &matrix_11;
};
void append_word(MatrixReferences matrix, SmallMatrix word) {
    auto &[matrix_00, matrix_01, matrix_10, matrix_11] = matrix;
    const auto next_a = (matrix_00 * word.a) + (matrix_01 * word.c);
    const auto next_b = (matrix_00 * word.b) + (matrix_01 * word.d);
    const auto next_c = (matrix_10 * word.a) + (matrix_11 * word.c);
    const auto next_d = (matrix_10 * word.b) + (matrix_11 * word.d);
    matrix_00 = next_a;
    matrix_01 = next_b;
    matrix_10 = next_c;
    matrix_11 = next_d;
}

// From x = 200h+r and inlet i<5, 5x+i = 1000h+(5r+i).
// The outlet is known at the parent. Only r and the actual lower inlet
// affect the three-digit successor and its MSD-first matrix.
struct OrderedSmallMatrices {
    SmallMatrix left;
    SmallMatrix right;
};
SmallMatrix join_mod(OrderedSmallMatrices pair, unsigned mod) {
    const auto [left, right] = pair;
    std::uint64_t matrix_00 = left.a;
    std::uint64_t matrix_01 = left.b;
    std::uint64_t matrix_10 = left.c;
    std::uint64_t matrix_11 = left.d;
    append_word({matrix_00, matrix_01, matrix_10, matrix_11}, right);
    return {
        std::uint16_t(matrix_00 % mod),
        std::uint16_t(matrix_01 % mod),
        std::uint16_t(matrix_10 % mod),
        std::uint16_t(matrix_11 % mod),
    };
}
#if defined(NC_CF_VECTOR_SEPARATOR) && defined(__x86_64__)
// For 0 <= x <= 999, floor(328*x/65536) = floor(x/200):
// even at x=999 the excess above x/200 is less than 1/200.
// Align the preceding outlet across the 128-bit lane seam.
// Keep the reinterpretations inside the AVX2 function. A generic function
// returning a 256-bit vector uses the baseline ABI on non-AVX targets.
using SixteenLanes = std::uint16_t __attribute__((vector_size(32)));
__attribute__((target("avx2"))) unsigned
parent_keys(const std::uint16_t *word, unsigned inlet, std::uint16_t *keys) {
    const auto input =
        _mm256_loadu_si256(reinterpret_cast<const __m256i *>(word));
    const auto high = _mm256_mulhi_epu16(input, _mm256_set1_epi16(328));
    const auto prior = _mm256_permute2x128_si256(
        _mm256_set1_epi16(static_cast<short>(inlet)), high, 0x21);
    const auto low_in = _mm256_alignr_epi8(high, prior, 14);
    const auto delta = __builtin_bit_cast(SixteenLanes, low_in) -
                       __builtin_bit_cast(SixteenLanes, high);
    const auto shifted =
        _mm256_mullo_epi16(__builtin_bit_cast(__m256i, delta),
                           _mm256_set1_epi16(carry_pair_radix));
    const auto index = __builtin_bit_cast(
        __m256i, __builtin_bit_cast(SixteenLanes, input) +
                     __builtin_bit_cast(SixteenLanes, shifted));
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(keys), index);
    return static_cast<unsigned>(_mm256_extract_epi16(high, 15));
}
#endif
struct TileOptions {
    long rows;
    long modulus;
    long cap;
    int vectorize;
};
bool parse_tile_options(PyObject *args, TileOptions &options) {
    PyObject *row_arg;
    PyObject *modulus_arg;
    PyObject *limit;
    int vectorize = 0;
    if (PyArg_ParseTuple(args, "OOO|p", &row_arg, &modulus_arg, &limit,
                         &vectorize) == 0) {
        return false;
    }
    if (!PyLong_CheckExact(row_arg) || !PyLong_CheckExact(modulus_arg) ||
        !PyLong_CheckExact(limit)) {
        PyErr_SetString(PyExc_TypeError, "integer tile geometry required");
        return false;
    }
    long rows = PyLong_AsLong(row_arg);
    long modulus = PyLong_AsLong(modulus_arg);
    long cap = PyLong_AsLong(limit);
    if (PyErr_Occurred() != nullptr) {
        return false;
    }
    if (rows < 1 || rows > row_count_limit ||
        (modulus != pow5_multiplier && modulus != modulus_twenty_five) ||
        cap < 0 || cap > maximum_tile_work) {
        PyErr_SetString(PyExc_ValueError, "invalid ordered source or budget");
        return false;
    }
    options = {rows, modulus, cap, vectorize};
    return true;
}
struct TileResponse {
    SmallMatrix product;
    std::uint16_t digits;
};
static_assert(sizeof(TileResponse) == response_record_bytes);
struct TileRun {
    std::uint16_t *word;
    TileResponse *table;
    unsigned &offset;
    long &work;
    long cap;
    unsigned &misses;
    unsigned &tiles;
    unsigned modulus;
    SmallMatrix &acc;
};
bool consume_tile_batch(TileRun run, const std::uint16_t *keys,
                        unsigned count) {
    for (unsigned lane = 0; lane < count; ++lane, ++run.offset) {
        run.work += 2;
        if (run.work > run.cap) {
            return false;
        }
        const unsigned key = keys[lane];
        auto &action = run.table[key];
        if (action.product.a == 0U) {
            run.work += 3;
            if (run.work > run.cap) {
                return false;
            }
            ++run.misses;
            action.digits =
                std::uint16_t((pow5_multiplier * (key % carry_pair_radix)) +
                              (key / carry_pair_radix));
            action.product = word_action(action.digits, {decimal_pair_radix});
        }
        run.word[run.offset] = action.digits;
        run.acc = join_mod({action.product, run.acc}, run.modulus);
        ++run.tiles;
    }
    return true;
}
PyObject *complete_tiles(PyObject * /*unused*/, PyObject *args) {
    TileOptions options{};
    if (!parse_tile_options(args, options)) {
        return nullptr;
    }
    const long rows = options.rows;
    const long modulus = options.modulus;
    const long cap = options.cap;
    if (cap < initial_work_charge) {
        Py_RETURN_NONE;
    }
    // One in-place physical frontier. 5^n < 10^n, so 1366 slots suffice.
    std::uint16_t word[physical_frontier_capacity];
    TileResponse table[decimal_chunk_radix]{};
    constexpr SmallMatrix one{1, 0, 0, 1};
    SmallMatrix total = one;
    word[0] = 1;
    unsigned length = 1;
    unsigned misses = 0;
    unsigned tiles = 0;
    unsigned edges = 0;
    unsigned batches = 0;
#if defined(NC_CF_VECTOR_SEPARATOR) && defined(__x86_64__)
    const bool vectorize =
        options.vectorize != 0 && __builtin_cpu_supports("avx2");
#endif
    long work = initial_work_charge;
    for (long row = 0; row < rows; ++row) {
        SmallMatrix acc = one;
        unsigned carry = 0;
        for (unsigned offset = 0; offset + 1 < length;) {
            unsigned count = 1;
            std::uint16_t keys[vector_batch_lanes];
#if defined(NC_CF_VECTOR_SEPARATOR) && defined(__x86_64__)
            if (vectorize && length - offset > vector_batch_lanes) {
                count = vector_batch_lanes;
                if (work + (2L * vector_batch_lanes) > cap) {
                    Py_RETURN_NONE;
                }
                carry = parent_keys(word + offset, carry, keys);
                ++batches;
            } else
#endif
            {
                keys[0] = std::uint16_t((word[offset] % carry_pair_radix) +
                                        (carry_pair_radix * carry));
                carry = word[offset] / carry_pair_radix;
            }
            if (!consume_tile_batch(
                    {
                        word,
                        table,
                        offset,
                        work,
                        cap,
                        misses,
                        tiles,
                        unsigned(modulus),
                        acc,
                    },
                    keys, count)) {
                Py_RETURN_NONE;
            }
        }
        // The only variable-width fringe is the unpadded leading block.
        unsigned top = (pow5_multiplier * word[length - 1]) + carry;
        unsigned width = 1 + static_cast<unsigned>(top >= decimal_radix) +
                         static_cast<unsigned>(top >= decimal_pair_radix) +
                         static_cast<unsigned>(top >= decimal_chunk_radix);
        work += width + 2;
        if (work > cap) {
            Py_RETURN_NONE;
        }
        edges += width;
        word[length - 1] = top % decimal_chunk_radix;
        if (top >= decimal_chunk_radix) {
            word[length++] = std::uint16_t(top / decimal_chunk_radix);
        }
        constexpr std::array<unsigned, 4> places{1, 10, 100, 1000};
        acc = join_mod({word_action(top, {places[width - 1]}), acc},
                       unsigned(modulus));
        total = join_mod({total, acc}, unsigned(modulus));
    }
    return Py_BuildValue("(IIIIIIIII)", unsigned(total.a), unsigned(total.b),
                         unsigned(total.c), unsigned(total.d), tiles, misses,
                         edges, length, batches);
}

struct DecimalWord {
    std::uint64_t value = 0;
    unsigned long width = 0;
    std::uint64_t place = 1;
};

bool parse_word(PyObject *args, DecimalWord &input) {
    PyObject *value_object = nullptr;
    PyObject *width_object = nullptr;
    if (PyArg_ParseTuple(args, "OO", &value_object, &width_object) == 0) {
        return false;
    }
    if (!PyLong_CheckExact(value_object) || !PyLong_CheckExact(width_object)) {
        PyErr_SetString(PyExc_TypeError,
                        "ordered source and width must be integers");
        return false;
    }
    input.value = PyLong_AsUnsignedLongLong(value_object);
    if (PyErr_Occurred() != nullptr) {
        return false;
    }
    input.width = PyLong_AsUnsignedLong(width_object);
    if (PyErr_Occurred() != nullptr) {
        return false;
    }
    if (input.width == 0 || input.width > max_input_digits) {
        PyErr_SetString(PyExc_ValueError,
                        "ordered digit width outside native range");
        return false;
    }

    for (unsigned long index = 1; index < input.width; ++index) {
        input.place *= decimal_radix;
    }
    if (input.value / input.place >= decimal_radix) {
        PyErr_SetString(PyExc_ValueError, "ordered source exceeds digit width");
        return false;
    }
    return true;
}

PyObject *ordered_product(PyObject * /*unused*/, PyObject *args) {
    DecimalWord input;
    if (!parse_word(args, input)) {
        return nullptr;
    }
    auto [value, width, place] = input;
    // Every coefficient is at most 10, so each entry is bounded by 11^16
    // and fits in uint64_t throughout the admitted 16-digit product.
    std::uint64_t matrix_00 = 1;
    std::uint64_t matrix_01 = 0;
    std::uint64_t matrix_10 = 0;
    std::uint64_t matrix_11 = 1;
    const auto leading = width % 2;
    for (unsigned long index = 0; index < leading;
         ++index, place /= decimal_radix) {
        const auto digit = value / place;
        value %= place;
        const auto next_a = (matrix_00 * (digit + 1)) + matrix_01;
        const auto next_c = (matrix_10 * (digit + 1)) + matrix_11;
        matrix_01 = matrix_00;
        matrix_00 = next_a;
        matrix_11 = matrix_10;
        matrix_10 = next_c;
    }
#ifdef __ARM_NEON
    if (width <= neon_max_width) {
        // The two lanes are the upper and lower rows of each column.
        // Every entry is at most 11^9, so uint32 lanes are exact here.
        const std::uint32_t first[] = {
            static_cast<std::uint32_t>(matrix_00),
            static_cast<std::uint32_t>(matrix_10),
        };
        const std::uint32_t second[] = {
            static_cast<std::uint32_t>(matrix_01),
            static_cast<std::uint32_t>(matrix_11),
        };
        uint32x2_t column0 = vld1_u32(first);
        uint32x2_t column1 = vld1_u32(second);
        while (place != 0U) {
            const auto lower = place / 10;
            const auto index = static_cast<std::size_t>(value / lower);
            value %= lower;
            const auto word = alphabet[index];
            const uint32x2_t next0 =
                vmla_n_u32(vmul_n_u32(column0, word.a), column1, word.c);
            const uint32x2_t next1 =
                vmla_n_u32(vmul_n_u32(column0, word.b), column1, word.d);
            column0 = next0;
            column1 = next1;
            place /= decimal_pair_radix;
        }
        matrix_00 = vget_lane_u32(column0, 0);
        matrix_10 = vget_lane_u32(column0, 1);
        matrix_01 = vget_lane_u32(column1, 0);
        matrix_11 = vget_lane_u32(column1, 1);
    }
#endif
    while (place != 0U) {
        const auto lower = place / 10;
        const auto index = static_cast<std::size_t>(value / lower);
        value %= lower;
        append_word({matrix_00, matrix_01, matrix_10, matrix_11},
                    alphabet[index]);
        place /= decimal_pair_radix;
    }
    return Py_BuildValue("(KKKK)", static_cast<unsigned long long>(matrix_00),
                         static_cast<unsigned long long>(matrix_01),
                         static_cast<unsigned long long>(matrix_10),
                         static_cast<unsigned long long>(matrix_11));
}

// A spatial macro miss: consume one bounded inlet (including the exact
// lower halo) and emit its fixed-width row matrices and packed local lanes.
// The Python Hashlife owner looks up the complete response before this call.
PyObject *spatial_ordered_tile(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t length = 0;
    int width = 0;
    int below = 0;
    int span = 0;
    if (PyArg_ParseTuple(args, "y#iii", &source, &length, &width, &below,
                         &span) == 0) {
        return nullptr;
    }
    if (width < 1 || width > max_input_digits || below < 0 || below > 4 ||
        span < 1 || span > 4 || below > span || length != width + below) {
        PyErr_SetString(PyExc_ValueError,
                        "spatial tile geometry outside native bounds");
        return nullptr;
    }
    std::array<unsigned, spatial_digit_capacity> digits{};
    for (int index = 0; index < length; ++index) {
        digits[static_cast<std::size_t>(index)] =
            static_cast<unsigned char>(source[index]);
        if (digits[static_cast<std::size_t>(index)] > neon_max_width) {
            PyErr_SetString(PyExc_ValueError, "invalid decimal spatial inlet");
            return nullptr;
        }
    }
    PyObject *out = PyTuple_New(span);
    if (out == nullptr) {
        return nullptr;
    }
    for (int tick = 0; tick < span; ++tick) {
        unsigned carry = 0;
        for (int index = 0; index < length; ++index) {
            const unsigned product =
                (5 * digits[static_cast<std::size_t>(index)]) + carry;
            digits[static_cast<std::size_t>(index)] = product % decimal_radix;
            carry = product / decimal_radix;
        }
        std::array<char, spatial_packed_capacity> packed{};
        for (int index = 0; index < width; ++index) {
            packed[3U * static_cast<std::size_t>(index)] =
                static_cast<char>(digits[static_cast<std::size_t>(below) +
                                         static_cast<std::size_t>(index)]);
        }
        std::uint64_t matrix_00 = 1;
        std::uint64_t matrix_01 = 0;
        std::uint64_t matrix_10 = 0;
        std::uint64_t matrix_11 = 1;
        int index = width - 1;
        if ((width % 2) != 0) {
            matrix_00 = digits[static_cast<std::size_t>(below) +
                               static_cast<std::size_t>(index)] +
                        1;
            matrix_01 = matrix_10 = 1;
            matrix_11 = 0;
            --index;
        }
        for (; index >= 1; index -= 2) {
            append_word({matrix_00, matrix_01, matrix_10, matrix_11},
                        alphabet[(decimal_radix *
                                  digits[static_cast<std::size_t>(below) +
                                         static_cast<std::size_t>(index)]) +
                                 digits[static_cast<std::size_t>(below) +
                                        static_cast<std::size_t>(index - 1)]]);
        }
        PyObject *row = Py_BuildValue(
            "(y#(KKKK))", packed.data(), 3 * static_cast<Py_ssize_t>(width),
            static_cast<unsigned long long>(matrix_00),
            static_cast<unsigned long long>(matrix_01),
            static_cast<unsigned long long>(matrix_10),
            static_cast<unsigned long long>(matrix_11));
        if (row == nullptr) {
            Py_DECREF(out);
            return nullptr;
        }
        PyTuple_SET_ITEM(out, tick, row);
    }
    return out;
}
// Each 32-byte record is the MSD-first continuant up to this cut. The
// buffer is private to the issuing process and uses its native byte order.
PyObject *prefix_bank(DecimalWord input) {
    auto [value, width, place] = input;
    using Matrix = std::array<std::uint64_t, 4>;
    constexpr auto record_size = 4 * sizeof(std::uint64_t);
    const auto bytes = static_cast<Py_ssize_t>((width + 1) * record_size);
    PyObject *bank = PyBytes_FromStringAndSize(nullptr, bytes);
    if (bank == nullptr) {
        return nullptr;
    }
    char *record = PyBytes_AsString(bank);
    Matrix matrix{1, 0, 0, 1};
    std::memcpy(record, matrix.data(), record_size);
    auto append = [&](std::uint64_t coefficient) {
        const auto [top, previous_top, bottom, previous_bottom] = matrix;
        matrix = {
            (top * coefficient) + previous_top,
            top,
            (bottom * coefficient) + previous_bottom,
            bottom,
        };
        record += record_size;
        std::memcpy(record, matrix.data(), record_size);
    };
    if (width % 2 != 0) {
        append((value / place) + 1);
        value %= place;
        place /= decimal_radix;
    }
    while (place != 0) {
        const auto lower = place / 10;
        const auto pair = alphabet[static_cast<std::size_t>(value / lower)];
        // The off-diagonal entries of A(x)A(y) are x and y in order.
        append(pair.b);
        append(pair.c);
        value %= lower;
        place /= decimal_pair_radix;
    }
    return bank;
}

PyObject *ordered_prefix_bank(PyObject * /*unused*/, PyObject *args) {
    DecimalWord input;
    return parse_word(args, input) ? prefix_bank(input) : nullptr;
}
#if defined(__SIZEOF_INT128__) && PY_VERSION_HEX >= 0x030D0000
// Two adjacent rows can share their base-100 input. At the settled cut,
// 5^n mod 10^6 = 15625 * (5^(n-6) mod 64). The high part of five
// times that suffix is exactly the inlet to the successor head.
using Row = std::array<std::uint64_t, 4>;
constexpr Row prepend(SmallMatrix word, Row row) {
    const auto [top, prior, bottom, previous] = row;
    return {
        (word.a * top) + (word.b * bottom),
        (word.a * prior) + (word.b * previous),
        (word.c * top) + (word.d * bottom),
        (word.c * prior) + (word.d * previous),
    };
}
struct Suffix {
    Row matrix;
    unsigned low, carry;
};
constexpr auto settled_phases() {
    std::array<Suffix, settled_phase_count> result{};
    unsigned residue = 1;
    for (auto &phase : result) {
        unsigned value = settled_suffix_factor * residue;
        phase.low = value;
        phase.carry = (pow5_multiplier * value) / settled_suffix_modulus;
        Row row{1, 0, 0, 1};
        for (unsigned pair = 0; pair < 3; ++pair) {
            row = prepend(alphabet[value % decimal_pair_radix], row);
            value /= decimal_pair_radix;
        }
        phase.matrix = row;
        residue = (pow5_multiplier * residue) % settled_phase_modulus;
    }
    return result;
}
constexpr auto suffixes = settled_phases();
struct CarryWord {
    SmallMatrix matrix;
    unsigned carry;
};
constexpr auto successor_words() {
    std::array<CarryWord, successor_table_size> result{};
    for (unsigned input = 0; input < result.size(); ++input) {
        result[input] = {
            alphabet[input % decimal_pair_radix],
            input / decimal_pair_radix,
        };
    }
    return result;
}
constexpr auto successors = successor_words();
constexpr SmallMatrix single(unsigned digit) {
    return {static_cast<std::uint16_t>(digit + 1), 1, 1, 0};
}
// 11^18 < 2^64 for each row; the complete two-row product is bounded
// by 11^36 < 2^128. Keep both rows in physical order and retain zeros.
using Wide = number_compiler::native::DoubleLimb;
PyObject *integer(Wide value) {
    if (value <= UINT64_MAX) {
        return PyLong_FromUnsignedLongLong(
            static_cast<unsigned long long>(value));
    }
    return PyLong_FromUnsignedNativeBytes(&value, sizeof(value), -1);
}
struct PairedRows {
    Row old_row, next_row;
    unsigned carry;
};
struct LowerRequest {
    std::uint64_t head;
    unsigned width;
    unsigned phase;
};
PairedRows lower_rows(LowerRequest request) {
    auto [head, width, phase] = request;
    Row old_row = suffixes[phase].matrix;
    Row next_row = suffixes[(phase + 1) % settled_phase_count].matrix;
    unsigned carry = suffixes[phase].carry;
    for (unsigned remaining = width - settled_suffix_digits; remaining >= 2;
         remaining -= 2) {
        const auto digits = static_cast<unsigned>(head % 100);
        head /= decimal_pair_radix;
        const auto response = successors[(5 * digits) + carry];
        old_row = prepend(alphabet[digits], old_row);
        next_row = prepend(response.matrix, next_row);
        carry = response.carry;
    }
    if (width % 2 != 0) {
        const auto digit = static_cast<unsigned>(head);
        const unsigned updated = (5 * digit) + carry;
        old_row = prepend(single(digit), old_row);
        next_row = prepend(single(updated % decimal_radix), next_row);
        carry = updated / decimal_radix;
    }
    return {old_row, next_row, carry};
}
struct OrderedRows {
    Row old_row;
    Row next_row;
};
PyObject *join_rows(OrderedRows pair) {
    const auto &[old_row, next_row] = pair;
    const auto [left00, left01, left10, left11] = old_row;
    const auto [right00, right01, right10, right11] = next_row;
    return Py_BuildValue(
        "(NNNN)", integer((Wide{left00} * right00) + (Wide{left01} * right10)),
        integer((Wide{left00} * right01) + (Wide{left01} * right11)),
        integer((Wide{left10} * right00) + (Wide{left11} * right10)),
        integer((Wide{left10} * right01) + (Wide{left11} * right11)));
}
struct PairRequest {
    std::uint64_t head;
    unsigned width;
    unsigned phase;
    unsigned next_width;
};
PyObject *pair_action(PairRequest request) {
    const auto [head, width, phase, next_width] = request;
    auto [old_row, next_row, carry] = lower_rows({head, width, phase});
    if (width + static_cast<unsigned>(carry != 0) != next_width) {
        PyErr_SetString(PyExc_ValueError,
                        "successor width disagrees with carry");
        return nullptr;
    }
    if (carry != 0) {
        next_row = prepend(single(carry), next_row);
    }
    return join_rows({old_row, next_row});
}
PyObject *settled_four(PyObject * /*unused*/, PyObject *args) {
    PyObject *source_object = nullptr;
    PyObject *widths = nullptr;
    PyObject *phase_object = nullptr;
    if (PyArg_ParseTuple(args, "OOO", &source_object, &widths, &phase_object) ==
        0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(source_object) || !PyLong_CheckExact(phase_object) ||
        !PyTuple_CheckExact(widths) || PyTuple_Size(widths) != 4) {
        PyErr_SetString(PyExc_TypeError,
                        "expected a source, four widths and a phase");
        return nullptr;
    }
    const auto source = PyLong_AsUnsignedLongLong(source_object);
    const auto phase = PyLong_AsUnsignedLong(phase_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (phase >= settled_phase_count || source > settled_source_limit) {
        PyErr_SetString(PyExc_ValueError,
                        "settled source or phase outside its bound");
        return nullptr;
    }
    std::array<unsigned, 4> sizes{};
    std::uint64_t value = source;
    std::uint64_t place = settled_suffix_modulus;
    unsigned width = settled_minimum_width;
    for (unsigned index = 0; index < sizes.size(); ++index) {
        while (value / place >= decimal_radix) {
            place *= decimal_radix;
            ++width;
        }
        auto *item = PyTuple_GetItem(widths, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_TypeError, "physical width must be integral");
            return nullptr;
        }
        const auto stated = PyLong_AsUnsignedLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (width != stated || width > settled_maximum_width ||
            value < settled_suffix_modulus ||
            (index == 0 &&
             value % settled_suffix_modulus != suffixes[phase].low)) {
            Py_RETURN_NONE;
        }
        sizes[index] = width;
        if (index < 3) {
            value *= pow5_multiplier;
        }
    }
    PyObject *first = pair_action({
        source / settled_suffix_modulus,
        sizes[0],
        static_cast<unsigned>(phase),
        sizes[1],
    });
    if (first == nullptr) {
        return nullptr;
    }
    PyObject *second = pair_action({
        modulus_twenty_five * source / settled_suffix_modulus,
        sizes[2],
        static_cast<unsigned>((phase + 2) % settled_phase_count),
        sizes[3],
    });
    if (second == nullptr) {
        Py_DECREF(first);
        return nullptr;
    }
    return Py_BuildValue("(NN)", first, second);
}

constexpr auto decimal_places() {
    std::array<std::uint64_t, decimal_place_count> places{};
    places[0] = 1;
    for (std::size_t index = 1; index < places.size(); ++index) {
        places[index] = decimal_radix * places[index - 1];
    }
    return places;
}
constexpr auto places = decimal_places();

// The ledger has already admitted the indexed successor prefix. Split both
// rows at its lower edge. Only the successor's upper word needs a prefix bank.
PyObject *indexed_pair(PyObject * /*unused*/, PyObject *args) {
    PyObject *high_obj = nullptr;
    PyObject *low_obj = nullptr;
    PyObject *width_obj = nullptr;
    PyObject *next_obj = nullptr;
    PyObject *phase_obj = nullptr;
    if (PyArg_ParseTuple(args, "OOOOO", &high_obj, &low_obj, &width_obj,
                         &next_obj, &phase_obj) == 0) {
        return nullptr;
    }
    for (auto *obj : {high_obj, low_obj, width_obj, next_obj, phase_obj}) {
        if (!PyLong_CheckExact(obj)) {
            PyErr_SetString(PyExc_TypeError,
                            "expected integral indexed pair inputs");
            return nullptr;
        }
    }
    const auto high = PyLong_AsUnsignedLongLong(high_obj);
    const auto low = PyLong_AsUnsignedLongLong(low_obj);
    const auto width = PyLong_AsUnsignedLong(width_obj);
    const auto next = PyLong_AsUnsignedLong(next_obj);
    const auto phase = PyLong_AsUnsignedLong(phase_obj);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (next < indexed_minimum_width || next > indexed_maximum_width ||
        width > next || width + 1 < next || phase >= settled_phase_count) {
        PyErr_SetString(PyExc_ValueError,
                        "indexed pair outside the admitted geometry");
        return nullptr;
    }
    const unsigned indexed = static_cast<unsigned>(next / 2);
    const unsigned lower = static_cast<unsigned>(next) - indexed;
    const unsigned upper = static_cast<unsigned>(width) - lower;
    if (high < places[upper - 1] || high >= places[upper] ||
        low >= places[lower] ||
        low % settled_suffix_modulus != suffixes[phase].low) {
        Py_RETURN_NONE;
    }
    auto [lower_old, lower_next, carry] = lower_rows(
        {low / settled_suffix_modulus, lower, static_cast<unsigned>(phase)});
    const auto next_high = (5 * high) + carry;
    if (next_high < places[indexed - 1] || next_high >= places[indexed]) {
        Py_RETURN_NONE;
    }
    PyObject *bank = prefix_bank({next_high, indexed, places[indexed - 1]});
    if (bank == nullptr) {
        return nullptr;
    }
    Row upper_next{};
    std::memcpy(upper_next.data(),
                PyBytes_AsString(bank) + (indexed * sizeof(Row)), sizeof(Row));
    Row upper_old{1, 0, 0, 1};
    auto digits = high;
    for (unsigned remaining = upper; remaining >= 2; remaining -= 2) {
        upper_old = prepend(alphabet[digits % decimal_pair_radix], upper_old);
        digits /= decimal_pair_radix;
    }
    if (upper % 2 != 0) {
        upper_old = prepend(single(static_cast<unsigned>(digits)), upper_old);
    }
    return Py_BuildValue("(NNN)", join_rows({upper_old, lower_old}),
                         join_rows({upper_next, lower_next}), bank);
}
#endif

PyObject *settled_mod25_period(PyObject * /*unused*/, PyObject *args) {
    return number_compiler::cf_temporal::settled_mod25_period(args, alphabet);
}

PyMethodDef methods[] = {
#ifdef __SIZEOF_INT128__
    {
        "mahler_range",
        mahler_range,
        METH_VARARGS,
        "Stream positive Mahler seeds through a finite first-exit bound.",
    },
#endif
    {
        "complete_tiles",
        complete_tiles,
        METH_VARARGS,
        "Compose parent-issued three-digit powers of five.",
    },
    {
        "pow5_faces",
        pow5_faces,
        METH_VARARGS,
        "Contract selected Pow5 top-port faces.",
    },
#ifdef __SIZEOF_INT128__
#ifdef NC_CF_VECTOR_SEPARATOR
    {
        "lucas_carry_stream",
        number_compiler::cf_lucas::carry_stream,
        METH_VARARGS,
        "Bounded stack for a contiguous unit carry face.",
    },
#endif
    {
        "lucas_carry_count",
        number_compiler::cf_lucas::carry_count,
        METH_VARARGS,
        "Exact selected or joint projective defect count.",
    },
    {
        "lucas_carry_parity",
        number_compiler::cf_lucas::carry_parity,
        METH_VARARGS,
        "Contract bounded arithmetic carry modes before suffix acquisition.",
    },
#endif
    {
        "settled_mod25_period",
        settled_mod25_period,
        METH_VARARGS,
        "Contract an admitted settled half-sheet into a modular period and "
        "prefix.",
    },
#ifdef __SIZEOF_INT128__
    {
        "fractional_batch",
        number_compiler::fractional_batch,
        METH_VARARGS,
        "Compose a bounded checkpoint-scale exact fractional guard.",
    },
#endif
#if PY_VERSION_HEX >= 0x030D0000
    {
        "antihydra_leaf",
        number_compiler::antihydra_leaf,
        METH_VARARGS,
        "Fold a bounded Antihydra return leaf with its ordered safety minimum.",
    },
#endif
#if defined(__SIZEOF_INT128__) && PY_VERSION_HEX >= 0x030D0000
    {
        "indexed_pair",
        indexed_pair,
        METH_VARARGS,
        "Compile both rows and the admitted successor prefixes.",
    },
    {
        "settled_four",
        settled_four,
        METH_VARARGS,
        "Compile two ordered pairs of settled rows.",
    },
#endif
    {
        "spatial_ordered_tile",
        spatial_ordered_tile,
        METH_VARARGS,
        "Compile a bounded spatial inlet into exact ordered row actions.",
    },
    {
        "ordered_product",
        ordered_product,
        METH_VARARGS,
        "Compile a bounded decimal continuant.",
    },
    {
        "ordered_prefix_bank",
        ordered_prefix_bank,
        METH_VARARGS,
        "Compile all ordered prefixes of one bounded decimal word.",
    },
    {nullptr, nullptr, 0, nullptr},
};
PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_cf_continuant",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace
extern "C" PyObject *number_compiler_cf_continuant_module_create() {
    PyObject *result = PyModule_Create(&module);
#ifdef NC_CF_VECTOR_SEPARATOR
    if ((result != nullptr) && number_compiler::cf_lucas::stream_available() &&
        PyModule_AddIntConstant(result, "LUCAS_STREAM_DEPTH",
                                lucas_stream_depth) < 0) {
        Py_DECREF(result);
        return nullptr;
    }
    if ((result != nullptr) &&
        number_compiler::cf_lucas::separator_available() &&
        PyModule_AddIntConstant(result, "LUCAS_SEPARATOR_LANES",
                                lucas_separator_lanes) < 0) {
        Py_DECREF(result);
        return nullptr;
    }
#endif
    return result;
}

#include "../native_common/module_init.h"
#include "../native_common/unsigned_limbs.hpp"
#include "antihydra_leaf.hpp"
#include "fractional_batch.hpp"
#include "lucas_carry.hpp"
#include "pow5_faces.hpp"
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
struct SmallMatrix {
    std::uint16_t a, b, c, d;
};
constexpr SmallMatrix word_action(unsigned value, unsigned start = 10) {
    unsigned matrix_00 = 1, matrix_01 = 0, matrix_10 = 0, matrix_11 = 1;
    for (unsigned place = start; place != 0U; place /= 10) {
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
    std::array<SmallMatrix, 100> words{};
    for (unsigned index = 0; index < words.size(); ++index) {
        words[index] = word_action(index);
    }
    return words;
}
constexpr auto alphabet = make_alphabet();

void append_word(std::uint64_t &matrix_00, std::uint64_t &matrix_01,
                 std::uint64_t &matrix_10, std::uint64_t &matrix_11,
                 SmallMatrix word) {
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
SmallMatrix join_mod(SmallMatrix left, SmallMatrix right, unsigned mod) {
    std::uint64_t matrix_00 = left.a, matrix_01 = left.b, matrix_10 = left.c,
                  matrix_11 = left.d;
    append_word(matrix_00, matrix_01, matrix_10, matrix_11, right);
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
__attribute__((target("avx2"))) static unsigned
parent_keys(const std::uint16_t *word, unsigned inlet, std::uint16_t *keys) {
    const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(word));
    const auto high = _mm256_mulhi_epu16(x, _mm256_set1_epi16(328));
    const auto prior =
        _mm256_permute2x128_si256(_mm256_set1_epi16(inlet), high, 0x21);
    const auto low_in = _mm256_alignr_epi8(high, prior, 14);
    const auto delta = _mm256_sub_epi16(low_in, high);
    const auto index =
        _mm256_add_epi16(x, _mm256_mullo_epi16(delta, _mm256_set1_epi16(200)));
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(keys), index);
    return _mm256_extract_epi16(high, 15);
}
#endif
PyObject *complete_tiles(PyObject * /*unused*/, PyObject *args) {
    PyObject *row_arg, *modulus_arg, *limit;
    int vectorize = 0;
    if (PyArg_ParseTuple(args, "OOO|p", &row_arg, &modulus_arg, &limit,
                         &vectorize) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(row_arg) || !PyLong_CheckExact(modulus_arg) ||
        !PyLong_CheckExact(limit)) {
        PyErr_SetString(PyExc_TypeError, "integer tile geometry required");
        return nullptr;
    }
    long rows = PyLong_AsLong(row_arg), modulus = PyLong_AsLong(modulus_arg),
         cap = PyLong_AsLong(limit);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (rows < 1 || rows > 4096 || (modulus != 5 && modulus != 25) || cap < 0 ||
        cap > 1000000) {
        PyErr_SetString(PyExc_ValueError, "invalid ordered source or budget");
        return nullptr;
    }
    if (cap < 2366) {
        Py_RETURN_NONE;
    }
    // One in-place physical frontier. 5^n < 10^n, so 1366 slots suffice.
    std::uint16_t word[1366];
    struct Response {
        SmallMatrix product;
        std::uint16_t digits;
    };
    static_assert(sizeof(Response) == 10);
    Response table[1000]{};
    constexpr SmallMatrix one{1, 0, 0, 1};
    SmallMatrix total = one;
    word[0] = 1;
    unsigned length = 1, misses = 0, tiles = 0, edges = 0, batches = 0;
#if defined(NC_CF_VECTOR_SEPARATOR) && defined(__x86_64__)
    vectorize = vectorize && __builtin_cpu_supports("avx2");
#endif
    long work = 2366;
    for (long row = 0; row < rows; ++row) {
        SmallMatrix acc = one;
        unsigned carry = 0;
        for (unsigned offset = 0; offset + 1 < length;) {
            unsigned count = 1;
            std::uint16_t keys[16];
#if defined(NC_CF_VECTOR_SEPARATOR) && defined(__x86_64__)
            if (vectorize && length - offset > 16) {
                count = 16;
                if (work + 32 > cap)
                    Py_RETURN_NONE;
                carry = parent_keys(word + offset, carry, keys);
                ++batches;
            } else
#endif
            {
                keys[0] = std::uint16_t((word[offset] % 200) + (200 * carry));
                carry = word[offset] / 200;
            }
            for (unsigned lane = 0; lane < count; ++lane, ++offset) {
                work += 2;
                if (work > cap) {
                    Py_RETURN_NONE;
                }
                const unsigned key = keys[lane];
                auto &action = table[key];
                if (action.product.a == 0U) {
                    work += 3;
                    if (work > cap) {
                        Py_RETURN_NONE;
                    }
                    ++misses;
                    action.digits =
                        std::uint16_t((5 * (key % 200)) + (key / 200));
                    action.product = word_action(action.digits, 100);
                }
                word[offset] = action.digits;
                acc = join_mod(action.product, acc, unsigned(modulus));
                ++tiles;
            }
        }
        // The only variable-width fringe is the unpadded leading block.
        unsigned top = (5 * word[length - 1]) + carry;
        unsigned width = 1 + static_cast<unsigned>(top >= 10) +
                         static_cast<unsigned>(top >= 100) +
                         static_cast<unsigned>(top >= 1000);
        work += width + 2;
        if (work > cap) {
            Py_RETURN_NONE;
        }
        edges += width;
        word[length - 1] = top % 1000;
        if (top >= 1000) {
            word[length++] = std::uint16_t(top / 1000);
        }
        constexpr std::array<unsigned, 4> places{1, 10, 100, 1000};
        acc = join_mod(word_action(top, places[width - 1]), acc,
                       unsigned(modulus));
        total = join_mod(total, acc, unsigned(modulus));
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
    if (input.width == 0 || input.width > 16) {
        PyErr_SetString(PyExc_ValueError,
                        "ordered digit width outside native range");
        return false;
    }

    for (unsigned long index = 1; index < input.width; ++index) {
        input.place *= 10;
    }
    if (input.value / input.place >= 10) {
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
    std::uint64_t matrix_00 = 1, matrix_01 = 0, matrix_10 = 0, matrix_11 = 1;
    const auto leading = width % 2;
    for (unsigned long index = 0; index < leading; ++index, place /= 10) {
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
    if (width <= 9) {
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
            place /= 100;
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
        append_word(matrix_00, matrix_01, matrix_10, matrix_11,
                    alphabet[index]);
        place /= 100;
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
    int width = 0, below = 0, span = 0;
    if (PyArg_ParseTuple(args, "y#iii", &source, &length, &width, &below,
                         &span) == 0) {
        return nullptr;
    }
    if (width < 1 || width > 16 || below < 0 || below > 4 || span < 1 ||
        span > 4 || below > span || length != width + below) {
        PyErr_SetString(PyExc_ValueError,
                        "spatial tile geometry outside native bounds");
        return nullptr;
    }
    std::array<unsigned, 20> digits{};
    for (int index = 0; index < length; ++index) {
        digits[static_cast<std::size_t>(index)] =
            static_cast<unsigned char>(source[index]);
        if (digits[static_cast<std::size_t>(index)] > 9) {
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
            digits[static_cast<std::size_t>(index)] = product % 10;
            carry = product / 10;
        }
        std::array<char, 48> packed{};
        for (int index = 0; index < width; ++index) {
            packed[3U * static_cast<std::size_t>(index)] =
                static_cast<char>(digits[static_cast<std::size_t>(below) +
                                         static_cast<std::size_t>(index)]);
        }
        std::uint64_t matrix_00 = 1, matrix_01 = 0, matrix_10 = 0,
                      matrix_11 = 1;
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
            append_word(
                matrix_00, matrix_01, matrix_10, matrix_11,
                alphabet[(10 * digits[static_cast<std::size_t>(below) +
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
        place /= 10;
    }
    while (place != 0) {
        const auto lower = place / 10;
        const auto pair = alphabet[static_cast<std::size_t>(value / lower)];
        // The off-diagonal entries of A(x)A(y) are x and y in order.
        append(pair.b);
        append(pair.c);
        value %= lower;
        place /= 100;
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
    std::array<Suffix, 16> result{};
    unsigned residue = 1;
    for (auto &phase : result) {
        unsigned value = 15625 * residue;
        phase.low = value;
        phase.carry = (5 * value) / 1000000;
        Row row{1, 0, 0, 1};
        for (unsigned pair = 0; pair < 3; ++pair) {
            row = prepend(alphabet[value % 100], row);
            value /= 100;
        }
        phase.matrix = row;
        residue = (5 * residue) % 64;
    }
    return result;
}
constexpr auto suffixes = settled_phases();
struct CarryWord {
    SmallMatrix matrix;
    unsigned carry;
};
constexpr auto successor_words() {
    std::array<CarryWord, 500> result{};
    for (unsigned input = 0; input < result.size(); ++input) {
        result[input] = {alphabet[input % 100], input / 100};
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
PairedRows lower_rows(std::uint64_t head, unsigned width, unsigned phase) {
    Row old_row = suffixes[phase].matrix;
    Row next_row = suffixes[(phase + 1) % 16].matrix;
    unsigned carry = suffixes[phase].carry;
    for (unsigned remaining = width - 6; remaining >= 2; remaining -= 2) {
        const auto digits = static_cast<unsigned>(head % 100);
        head /= 100;
        const auto response = successors[(5 * digits) + carry];
        old_row = prepend(alphabet[digits], old_row);
        next_row = prepend(response.matrix, next_row);
        carry = response.carry;
    }
    if (width % 2 != 0) {
        const auto digit = static_cast<unsigned>(head);
        const unsigned updated = (5 * digit) + carry;
        old_row = prepend(single(digit), old_row);
        next_row = prepend(single(updated % 10), next_row);
        carry = updated / 10;
    }
    return {old_row, next_row, carry};
}
PyObject *join_rows(Row old_row, Row next_row) {
    const auto [left00, left01, left10, left11] = old_row;
    const auto [right00, right01, right10, right11] = next_row;
    return Py_BuildValue(
        "(NNNN)", integer((Wide{left00} * right00) + (Wide{left01} * right10)),
        integer((Wide{left00} * right01) + (Wide{left01} * right11)),
        integer((Wide{left10} * right00) + (Wide{left11} * right10)),
        integer((Wide{left10} * right01) + (Wide{left11} * right11)));
}
PyObject *pair_action(std::uint64_t head, unsigned width, unsigned phase,
                      unsigned next_width) {
    auto [old_row, next_row, carry] = lower_rows(head, width, phase);
    if (width + static_cast<unsigned>(carry != 0) != next_width) {
        PyErr_SetString(PyExc_ValueError,
                        "successor width disagrees with carry");
        return nullptr;
    }
    if (carry != 0) {
        next_row = prepend(single(carry), next_row);
    }
    return join_rows(old_row, next_row);
}
PyObject *settled_four(PyObject * /*unused*/, PyObject *args) {
    PyObject *source_object = nullptr, *widths = nullptr,
             *phase_object = nullptr;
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
    if (phase >= 16 || source > 999999999999999999ULL) {
        PyErr_SetString(PyExc_ValueError,
                        "settled source or phase outside its bound");
        return nullptr;
    }
    std::array<unsigned, 4> sizes{};
    std::uint64_t value = source;
    std::uint64_t place = 1000000;
    unsigned width = 7;
    for (unsigned index = 0; index < sizes.size(); ++index) {
        while (value / place >= 10) {
            place *= 10;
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
        if (width != stated || width > 18 || value < 1000000 ||
            (index == 0 && value % 1000000 != suffixes[phase].low)) {
            Py_RETURN_NONE;
        }
        sizes[index] = width;
        if (index < 3) {
            value *= 5;
        }
    }
    PyObject *first = pair_action(source / 1000000, sizes[0],
                                  static_cast<unsigned>(phase), sizes[1]);
    if (first == nullptr) {
        return nullptr;
    }
    PyObject *second =
        pair_action(25 * source / 1000000, sizes[2],
                    static_cast<unsigned>((phase + 2) % 16), sizes[3]);
    if (second == nullptr) {
        Py_DECREF(first);
        return nullptr;
    }
    return Py_BuildValue("(NN)", first, second);
}

constexpr auto decimal_places() {
    std::array<std::uint64_t, 19> places{};
    places[0] = 1;
    for (std::size_t index = 1; index < places.size(); ++index) {
        places[index] = 10 * places[index - 1];
    }
    return places;
}
constexpr auto places = decimal_places();

// The ledger has already admitted the indexed successor prefix. Split both
// rows at its lower edge. Only the successor's upper word needs a prefix bank.
PyObject *indexed_pair(PyObject * /*unused*/, PyObject *args) {
    PyObject *high_obj = nullptr, *low_obj = nullptr, *width_obj = nullptr,
             *next_obj = nullptr, *phase_obj = nullptr;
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
    if (next < 28 || next > 32 || width > next || width + 1 < next ||
        phase >= 16) {
        PyErr_SetString(PyExc_ValueError,
                        "indexed pair outside the admitted geometry");
        return nullptr;
    }
    const unsigned indexed = static_cast<unsigned>(next / 2);
    const unsigned lower = static_cast<unsigned>(next) - indexed;
    const unsigned upper = static_cast<unsigned>(width) - lower;
    if (high < places[upper - 1] || high >= places[upper] ||
        low >= places[lower] || low % 1000000 != suffixes[phase].low) {
        Py_RETURN_NONE;
    }
    auto [lower_old, lower_next, carry] =
        lower_rows(low / 1000000, lower, static_cast<unsigned>(phase));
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
        upper_old = prepend(alphabet[digits % 100], upper_old);
        digits /= 100;
    }
    if (upper % 2 != 0) {
        upper_old = prepend(single(static_cast<unsigned>(digits)), upper_old);
    }
    return Py_BuildValue("(NNN)", join_rows(upper_old, lower_old),
                         join_rows(upper_next, lower_next), bank);
}
#endif

// Fixed-ring settled half-sheet terminal. The Python owner authenticates
// the exponent/cut and admits the complete tile before native dispatch.
using TemporalMatrix = std::array<unsigned, 4>;
using TemporalJet = std::array<int, 3>;

TemporalMatrix temporal_join(TemporalMatrix left, TemporalMatrix right) {
    return {
        ((left[0] * right[0]) + (left[1] * right[2])) % 25,
        ((left[0] * right[1]) + (left[1] * right[3])) % 25,
        ((left[2] * right[0]) + (left[3] * right[2])) % 25,
        ((left[2] * right[1]) + (left[3] * right[3])) % 25,
    };
}

int residue5(int value) { return ((value % 5) + 5) % 5; }

TemporalMatrix temporal_change(TemporalMatrix matrix, TemporalJet jet) {
    return temporal_join(
        {
            static_cast<unsigned>((26 + (5 * jet[0])) % 25),
            static_cast<unsigned>(5 * jet[1]),
            static_cast<unsigned>(5 * jet[2]),
            static_cast<unsigned>((26 - (5 * jet[0])) % 25),
        },
        matrix);
}

PyObject *settled_mod25_period(PyObject * /*unused*/, PyObject *args) {
    PyObject *source_object = nullptr;
    PyObject *cut_object = nullptr;
    PyObject *width_object = nullptr;
    PyObject *prefix_object = nullptr;
    if (PyArg_ParseTuple(args, "OOOO", &source_object, &cut_object,
                         &width_object, &prefix_object) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(source_object) || !PyLong_CheckExact(cut_object) ||
        !PyLong_CheckExact(width_object) || !PyLong_CheckExact(prefix_object)) {
        PyErr_SetString(PyExc_TypeError,
                        "temporal tile requires exact integers");
        return nullptr;
    }
    auto residue = PyLong_AsUnsignedLongLong(source_object);
    const auto cut = PyLong_AsUnsignedLong(cut_object);
    const auto width = PyLong_AsUnsignedLong(width_object);
    const auto prefix_rows = PyLong_AsUnsignedLong(prefix_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (cut < 4 || cut > 18 || width == 0 || width > cut ||
        prefix_rows > (1U << (cut - 2))) {
        PyErr_SetString(PyExc_ValueError, "invalid settled temporal tile");
        return nullptr;
    }
    std::array<std::uint64_t, 19> local_places{};
    local_places[0] = 1;
    std::uint64_t five_power = 1;
    for (unsigned index = 1; index <= cut; ++index) {
        local_places[index] = 10 * local_places[index - 1];
        five_power *= 5;
    }
    const auto radix = local_places[cut];
    if (residue >= radix || residue % five_power != 0 ||
        (residue / five_power) % 4 != 1) {
        PyErr_SetString(PyExc_ValueError, "unsettled temporal residue");
        return nullptr;
    }
    const auto half = 1U << (cut - 3);
    const auto target = prefix_rows <= half ? prefix_rows : prefix_rows - half;
    TemporalMatrix full{1, 0, 0, 1}, prefix = full;
    TemporalJet jet{0, 0, 0}, prefix_jet = jet;
    int determinant = 1;
    for (unsigned row = 0; row < half; ++row) {
        if (row == target) {
            prefix = full;
            prefix_jet = jet;
        }
        const int sign = residue / local_places[cut - 1] < 5 ? 1 : -1;
        const int entry_00 = static_cast<int>(full[0]),
                  entry_10 = static_cast<int>(full[2]);
        const int weight = sign * determinant;
        jet = {
            residue5(jet[0] - (weight * entry_00 * entry_10)),
            residue5(jet[1] + (weight * entry_00 * entry_00)),
            residue5(jet[2] - (weight * entry_10 * entry_10)),
        };
        auto value = residue / local_places[cut - width];
        auto remaining = width;
        if ((remaining % 2) != 0U) {
            const auto digit =
                static_cast<unsigned>(value / local_places[remaining - 1]);
            value %= local_places[remaining - 1];
            full = temporal_join(full, {digit + 1, 1, 1, 0});
            --remaining;
        }
        while (remaining != 0U) {
            remaining -= 2;
            const auto word = alphabet[value / local_places[remaining]];
            value %= local_places[remaining];
            full = temporal_join(full, {word.a, word.b, word.c, word.d});
        }
        if (width % 2 != 0U) {
            determinant = -determinant;
        }
        residue = 5 * residue % radix;
    }
    if (target == half) {
        prefix = full;
        prefix_jet = jet;
    }
    const auto result = temporal_join(full, temporal_change(full, jet));
    unsigned joins = 2;
    if (prefix_rows > half) {
        prefix = temporal_join(full, temporal_change(prefix, prefix_jet));
        joins = 4;
    }
    return Py_BuildValue("((IIII)(IIII)I)", result[0], result[1], result[2],
                         result[3], prefix[0], prefix[1], prefix[2], prefix[3],
                         joins);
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
        PyModule_AddIntConstant(result, "LUCAS_STREAM_DEPTH", 23) < 0) {
        Py_DECREF(result);
        return nullptr;
    }
    if ((result != nullptr) &&
        number_compiler::cf_lucas::separator_available() &&
        PyModule_AddIntConstant(result, "LUCAS_SEPARATOR_LANES", 64) < 0) {
        Py_DECREF(result);
        return nullptr;
    }
#endif
    return result;
}

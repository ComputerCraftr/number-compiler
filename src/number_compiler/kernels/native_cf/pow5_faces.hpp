#ifndef NUMBER_COMPILER_POW5_FACES_HPP
#define NUMBER_COMPILER_POW5_FACES_HPP

#include <Python.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <new>
#include <stdexcept>
#include <vector>

namespace pow5_faces_detail {
constexpr int kResultItems = 177;
constexpr int kBytesIndex = 7;
constexpr int kWorkIndex = 6;
constexpr int kLogBlockIndex = 5;
constexpr int kMaxBytes = 8388608;
constexpr int kMaxWork = 1000000;
constexpr int kMaxPrecision = 52;
constexpr int kMaxFace = 24;
constexpr int kArgumentCount = 8;
constexpr int kJetSize = 7;
constexpr int kRadixSortBits = 10;
constexpr int kCoordinateBits = 32;
constexpr int kMaxDegree = 6;
constexpr int kSumRowSize = 8;
constexpr int kDecimalPairs = 100;
constexpr int kDecimalCeiling = 99;
constexpr int kDecimalBase = 10;
constexpr int kFaceTensSpan = 20;
constexpr int kFaceAxis = 5;
constexpr int kRadix = 5;
constexpr int kWordBits = 64;
constexpr int kFaceCount = 25;
using Word = unsigned long long;
constexpr unsigned prime = 65537;
using Jet = std::array<std::uint32_t, kJetSize>;
struct Range {
    Word lo, hi;
    unsigned face;
};
struct Point {
    std::uint32_t high, index;
};
struct Limit : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct Engine {
    unsigned precision_bits, stride_bits, mode, log_block;
    int target;
    Word seed, max_work, max_bytes, work = 0, bytes = 0, modulus, mask, period,
                                    block_size, block_count, q0, gain;
    std::array<Range, kDecimalPairs> ranges{};
    unsigned nr = 0;
    std::array<Jet, kFaceCount> output{};
    void charge(Word length = 1) {
        if (length > max_work - work) {
            throw Limit("Pow5 face work budget exceeded");
        }
        work += length;
    }
    static Word mul(Word factor_one, Word factor_two, Word mask) {
        return (factor_one * factor_two) & mask;
    }
    // Here a,b < modulus <= 2^52. Every intermediate remainder fits 64 bits.
    struct MulAddDiv {
        Word left;
        Word length;
        Word right;
        Word modulus;
    };
    static Word mul_add_div(MulAddDiv input) {
        const auto [left, length, right, modulus] = input;
        Word column = 0;
        Word rem = 0;
        for (unsigned idx = kWordBits; idx-- > 0;) {
            column *= 2;
            rem = (rem * 2) + ((((length >> idx) & 1U) != 0U) ? left : 0);
            column += rem / modulus;
            rem %= modulus;
        }
        return column + ((rem + right) / modulus);
    }
    struct Power {
        Word left;
        Word length;
        Word mask;
    };
    static Word power(Power input) {
        auto [left, length, mask] = input;
        Word value = 1;
        while (length != 0U) {
            if ((length & 1U) != 0U) {
                value = mul(value, left, mask);
            }
            left = mul(left, left, mask);
            length >>= 1U;
        }
        return value;
    }
    static Jet choose(Word length) {
        static constexpr unsigned inv[] = {
            1, 1, 32769, 21846, 49153, 26215, 10923,
        };
        Jet left{};
        left[0] = 1;
        for (unsigned degree = 1; degree <= kMaxDegree; ++degree) {
            left[degree] = std::uint32_t(
                (Word(left[degree - 1]) *
                 ((length + prime - (degree - 1)) % prime) % prime) *
                inv[degree] % prime);
        }
        return left;
    }
    struct Parameters {
        unsigned input_precision;
        unsigned sum_coefficients;
        Word seed_;
        int input_target;
        unsigned input_mode;
        unsigned mm;
        Word factor;
        Word right;
    };
    explicit Engine(Parameters input)
        : precision_bits(input.input_precision),
          stride_bits(input.sum_coefficients), mode(input.input_mode),
          log_block(input.mm), target(input.input_target), seed(input.seed_),
          max_work(input.factor), max_bytes(input.right),
          modulus(Word(1) << input.input_precision), mask(modulus - 1),
          period(Word(1) << (input.input_precision - input.sum_coefficients)),
          block_size(Word(1) << input.mm), block_count(period / block_size),
          q0(power({kRadix, input.seed_ - input.input_precision, mask})),
          gain(power({kRadix, Word(1) << (input.sum_coefficients - 2), mask})) {
    }
    void make_ranges() {
        for (unsigned digit = 0; digit < kDecimalPairs; ++digit) {
            unsigned face = (kFaceAxis * (digit / kFaceTensSpan)) +
                            ((digit % kDecimalBase) / 2);
            if (target >= 0 && face != unsigned(target)) {
                continue;
            }
            Word lo =
                (((Word(digit) * modulus) + kDecimalCeiling) / kDecimalPairs);
            Word hi = (((Word(digit + 1) * modulus) + kDecimalCeiling) /
                       kDecimalPairs);
            if (lo == hi) {
                continue;
            }
            if ((nr != 0U) && ranges[nr - 1].face == face &&
                ranges[nr - 1].hi == lo) {
                ranges[nr - 1].hi = hi;
            } else {
                ranges[nr++] = {lo, hi, face};
            }
        }
    }
    using Triangle = std::array<Jet, kJetSize>;
    static unsigned add(unsigned left, unsigned right) {
        return (left + right) % prime;
    }
    static unsigned sub(unsigned left, unsigned right) {
        return (left + prime - right) % prime;
    }
    static unsigned multiply(unsigned left, unsigned right) {
        return unsigned(Word(left) * right % prime);
    }
    static unsigned inverse(unsigned left) {
        static constexpr unsigned inv[] = {
            0, 1, 32769, 21846, 49153, 26215, 10923, 18725,
        };
        if (left > kJetSize || (left == 0U)) {
            throw std::logic_error("unsupported small inverse");
        }
        return inv[left];
    }
    static unsigned comb(unsigned length, unsigned precision_bits) {
        static constexpr unsigned binomial_table[8][8] = {
            {1},
            {1, 1},
            {1, 2, 1},
            {1, 3, 3, 1},
            {1, 4, 6, 4, 1},
            {1, 5, 10, 10, 5, 1},
            {1, 6, 15, 20, 15, 6, 1},
            {1, 7, 21, 35, 35, 21, 7, 1},
        };
        return binomial_table[length][precision_bits];
    }
    struct Pmod {
        Word left;
        unsigned length;
    };
    static unsigned pmod(Pmod input) {
        auto [left, length] = input;
        unsigned item = 1;
        unsigned right = unsigned(left % prime);
        while ((length--) != 0U) {
            item = multiply(item, right);
        }
        return item;
    }
    using SumRows = std::array<std::array<unsigned, kSumRowSize>, kJetSize>;
    static SumRows sum_rows() {
        SumRows rows{};
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            rows[row][row + 1] = inverse(row + 1);
            for (unsigned degree = 0; degree < row; ++degree) {
                for (unsigned order = 0; order <= degree + 1; ++order) {
                    rows[row][order] =
                        sub(rows[row][order],
                            multiply(multiply(comb(row + 1, degree),
                                              rows[degree][order]),
                                     inverse(row + 1)));
                }
            }
        }
        return rows;
    }
    struct Frame {
        Word length, left, right, modulus, first, second;
        unsigned stage;
        Triangle value;
    };
    static constexpr unsigned limit = 129;
    struct TriangleRun {
        std::array<Frame, limit> &stack;
        unsigned &size;
        Triangle &result;
        unsigned depth;
        const SumRows &sum_coefficients;
    };
    void triangle_start(TriangleRun ctx) {
        auto &[stack, size, result, depth, sum_coefficients] = ctx;
        Frame &frame = stack[size - 1];
        charge();
        frame.value = {};
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            for (unsigned order = 0; order <= row + 1; ++order) {
                frame.value[row][0] = add(
                    frame.value[row][0], multiply(sum_coefficients[row][order],
                                                  pmod({frame.length, order})));
            }
        }
        if (frame.length == 0U) {
            result = frame.value;
            --size;
            return;
        }
        if (frame.left >= frame.modulus || frame.right >= frame.modulus) {
            frame.first = frame.left / frame.modulus;
            frame.second = frame.right / frame.modulus;
            frame.stage = 1;
            if (size >= limit - depth) {
                throw Limit("Pow5 triangle budget depth exceeded");
            }
            Frame child{};
            child.length = frame.length;
            child.left = frame.left % frame.modulus;
            child.right = frame.right % frame.modulus;
            child.modulus = frame.modulus;
            stack[size++] = child;
            return;
        }
        if (frame.left == 0U) {
            result = frame.value;
            --size;
            return;
        }
        frame.first = mul_add_div(
            {frame.left, frame.length - 1, frame.right, frame.modulus});
        if (frame.first == 0U) {
            result = frame.value;
            --size;
            return;
        }
        frame.stage = 2;
        if (size >= limit - depth) {
            throw Limit("Pow5 triangle budget depth exceeded");
        }
        Frame child{};
        child.length = frame.first;
        child.left = frame.modulus;
        child.right = frame.modulus - frame.right + frame.left - 1;
        child.modulus = frame.left;
        stack[size++] = child;
    }
    struct TriangleFinish {
        Frame &frame;
        Triangle &result;
        const SumRows &sum_coefficients;
    };
    void finish_first(TriangleFinish ctx) {
        auto &[frame, result, sum_coefficients] = ctx;
        Triangle partial{};
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            for (unsigned column = 0; column + row <= kMaxDegree; ++column) {
                for (unsigned idx = 0; idx <= column; ++idx) {
                    if (idx == 0U) {
                        charge();
                    }
                    partial[row][column] = add(
                        partial[row][column],
                        multiply(multiply(comb(column, idx),
                                          pmod({frame.first, column - idx})),
                                 result[row + column - idx][idx]));
                }
            }
        }
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            for (unsigned column = 0; column + row <= kMaxDegree; ++column) {
                frame.value[row][column] = 0;
                charge();
                for (unsigned idx = 0; idx <= column; ++idx) {
                    frame.value[row][column] = add(
                        frame.value[row][column],
                        multiply(multiply(comb(column, idx),
                                          pmod({frame.second, column - idx})),
                                 partial[row][idx]));
                }
            }
        }
    }
    void finish_second(TriangleFinish ctx) {
        auto &[frame, result, sum_coefficients] = ctx;
        Triangle partial{};
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            for (unsigned order = 0; row + order < kMaxDegree; ++order) {
                for (unsigned idx = 1; idx <= row + 1; ++idx) {
                    if (idx == 1) {
                        charge();
                    }
                    partial[row][order] =
                        add(partial[row][order],
                            multiply(sum_coefficients[row][idx],
                                     result[order][idx]));
                }
            }
        }
        for (unsigned row = 0; row <= kMaxDegree; ++row) {
            for (unsigned column = 1; row + column <= kMaxDegree; ++column) {
                unsigned val =
                    multiply(pmod({frame.first, column}), frame.value[row][0]);
                charge();
                for (unsigned order = 0; order < column; ++order) {
                    val = sub(val, multiply(comb(column, order),
                                            partial[row][order]));
                }
                frame.value[row][column] = val;
            }
        }
    }
    struct TriangleInput {
        Word length;
        Word left;
        Word right;
        Word divisor;
        unsigned depth;
        const SumRows &sum_coefficients;
    };
    Triangle triangle(TriangleInput input) {
        const auto &[length, left, right, divisor, depth, sum_coefficients] =
            input;
        const Word need = sizeof(Engine) + (sizeof(Frame) * limit) +
                          (sizeof(Triangle) * 2) + sizeof(sum_coefficients) +
                          (sizeof(Jet) * 4);
        if (need > max_bytes) {
            throw Limit("Pow5 triangle workspace budget exceeded");
        }
        bytes = std::max(bytes, need);
        std::array<Frame, limit> stack;
        unsigned size = 1;
        stack[0] = {length, left, right, divisor, 0, 0, 0, {}};
        Triangle result{};
        while (size != 0U) {
            Frame &frame = stack[size - 1];
            if (frame.stage == 0) {
                triangle_start({stack, size, result, depth, sum_coefficients});
                continue;
            }
            if (frame.stage == 1) {
                finish_first({frame, result, sum_coefficients});
            } else {
                finish_second({frame, result, sum_coefficients});
            }
            result = frame.value;
            --size;
        }
        return result;
    }
    Jet moments(Word length, Word left, Word right, Word divisor,
                const SumRows &sum_coefficients) {
        Triangle tick =
            triangle({length, left, right, divisor, 0, sum_coefficients});
        Jet out{};
        for (unsigned digit = 0; digit <= kMaxDegree; ++digit) {
            for (unsigned column = 0; column <= digit; ++column) {
                for (unsigned row = 0; row + column <= digit; ++row) {
                    if (column == 0 && row == 0) {
                        charge();
                    }
                    unsigned term = multiply(comb(digit, column),
                                             comb(digit - column, row));
                    term = multiply(term, pmod({left, row}));
                    term = multiply(term, pmod({right, digit - row - column}));
                    term = multiply(
                        term,
                        pmod({(prime - (divisor % prime)) % prime, column}));
                    out[digit] =
                        add(out[digit], multiply(term, tick[row][column]));
                }
            }
        }
        return out;
    }
    struct InvertedBlock {
        Word left;
        Word stride;
        Word base;
        Word off;
        Word inv;
        const SumRows &sum_coefficients;
    };
    void inverted_block(InvertedBlock block) {
        const auto &[left, stride, base, off, inv, sum_coefficients] = block;
        for (unsigned value = 0; value < nr; ++value) {
            charge();
            auto rr = ranges[value];
            auto bound = [&](Word item) {
                return item <= off ? Word(0)
                                   : (((item - off) + stride - 1) / stride);
            };
            Word lo = bound(rr.lo);
            Word hi = bound(rr.hi);
            if (lo >= hi) {
                continue;
            }
            Word right =
                (inv * ((lo - base) & (block_count - 1))) & (block_count - 1);
            Jet mm =
                moments(hi - lo, inv, right, block_count, sum_coefficients);
            Jet poly{};
            poly[0] = 1;
            for (unsigned degree = 0; degree <= kMaxDegree; ++degree) {
                unsigned acc = 0;
                for (unsigned digit = 0; digit <= degree; ++digit) {
                    acc = add(acc, multiply(poly[digit], mm[digit]));
                }
                output[rr.face][degree] = add(output[rr.face][degree], acc);
                if (degree == kMaxDegree) {
                    break;
                }
                Jet next{};
                unsigned scale = unsigned((left + prime - degree) % prime);
                unsigned lane = unsigned(block_size % prime);
                unsigned invj = inverse(degree + 1);
                for (unsigned digit = 0; digit <= degree; ++digit) {
                    next[digit] =
                        add(next[digit],
                            multiply(multiply(poly[digit], scale), invj));
                    next[digit + 1] =
                        add(next[digit + 1],
                            multiply(multiply(poly[digit], lane), invj));
                }
                poly = next;
            }
        }
    }
    void inverted() {
        unsigned expected = (precision_bits + 1) / 2 > stride_bits
                                ? ((precision_bits + 1) / 2) - stride_bits
                                : 0;
        if (log_block != expected) {
            throw std::invalid_argument("Pow5 inverse guard failed");
        }
        if (block_size > max_work) {
            throw Limit("Pow5 point budget exceeded");
        }
        Word stride = modulus / block_count;
        Word delta = (power({gain, block_size, mask}) - 1) & mask;
        if ((delta % stride) != 0U) {
            throw std::invalid_argument("Pow5 inverse stride failed");
        }
        SumRows sum_coefficients = sum_rows();
        Word qa = q0;
        for (Word left = 0; left < block_size; ++left) {
            charge();
            Word base = qa / stride;
            Word off = qa % stride;
            Word product = qa * (delta / stride);
            if (block_count > 1 && ((product & 1U) == 0U)) {
                throw std::invalid_argument("Pow5 inverse unit failed");
            }
            Word inv = 1;
            for (unsigned degree = 0; degree < kMaxDegree; ++degree) {
                inv *= 2 - (product * inv);
            }
            inv &= block_count - 1;
            inverted_block({left, stride, base, off, inv, sum_coefficients});
            qa = mul(qa, gain, mask);
        }
    }
    void sort_points(std::vector<Point> &points) {
        constexpr Word radix = 1024;
        // The low s bits are constant on the admitted orbit. Charge
        // every histogram and scatter operation and every bucket reset.
        const Word passes = (precision_bits - stride_bits + 9) / 10;
        charge(passes * ((2 * block_size) + radix));
        std::vector<Point> scratch(block_size);
        for (unsigned shift = 0; shift < precision_bits - stride_bits;
             shift += kRadixSortBits) {
            std::array<std::uint32_t, radix> offsets{};
            for (const auto &row : points) {
                ++offsets[(row.high >> shift) & (radix - 1)];
            }
            std::uint32_t pos = 0;
            for (auto &value : offsets) {
                auto length = value;
                value = pos;
                pos += length;
            }
            for (const auto &row : points) {
                scratch[offsets[(row.high >> shift) & (radix - 1)]++] = row;
            }
            points.swap(scratch);
        }
    }
    void fill_prefix(const std::vector<Point> &points,
                     std::vector<Jet> &prefix) {
        for (Word idx = 0; idx < block_size; ++idx) {
            charge();
            Jet right = choose(points[idx].index);
            for (unsigned degree = 0; degree < kJetSize; ++degree) {
                prefix[idx + 1][degree] =
                    (prefix[idx][degree] + right[degree]) % prime;
            }
        }
    }
    void additive() {
        Word step = power({gain, block_size, mask});
        if (log_block + (2 * stride_bits) < precision_bits ||
            mul((step - 1) & mask, (gain - 1) & mask, mask) != 0) {
            throw std::invalid_argument("Pow5 additive guard failed");
        }
        if (block_size > max_work ||
            block_size >
                (std::numeric_limits<std::size_t>::max() / sizeof(Point)) - 1) {
            throw Limit("Pow5 point budget exceeded");
        }
        // The common low s bits live in q0. The high part and index
        // each fit a single 32-bit word on this bounded split.
        if (precision_bits - stride_bits > kCoordinateBits) {
            throw Limit("Pow5 additive coordinate exceeds split budget");
        }
        constexpr Word radix = 1024;
        Word sort_bytes =
            (2 * block_size * sizeof(Point)) + (radix * sizeof(std::uint32_t));
        Word prefix_bytes =
            (block_size * sizeof(Point)) + ((block_size + 1) * sizeof(Jet));
        Word mem = sizeof(Engine) + std::max(sort_bytes, prefix_bytes);
        if (mem > max_bytes) {
            throw Limit("Pow5 face workspace budget exceeded");
        }
        bytes = mem;
        std::vector<Point> points;
        points.reserve(block_size);
        Word column = q0;
        for (Word idx = 0; idx < block_size; ++idx) {
            charge();
            points.push_back(
                {std::uint32_t(column >> stride_bits), std::uint32_t(idx)});
            column = mul(column, gain, mask);
        }
        sort_points(points);
        std::vector<Jet> prefix(block_size + 1);
        fill_prefix(points, prefix);
        auto bound = [&](Word item) {
            const Word low = q0 & ((Word(1) << stride_bits) - 1);
            const Word high = (item >> stride_bits) +
                              ((item & ((Word(1) << stride_bits) - 1)) > low);
            return std::size_t(
                std::lower_bound(points.begin(), points.end(), high,
                                 [](const Point &left, Word right) {
                                     return left.high < right;
                                 }) -
                points.begin());
        };
        Word qt = q0;
        for (Word tick = 0; tick < block_count; ++tick) {
            charge();
            Word shift = (qt - q0) & mask;
            Jet top = choose(tick * block_size);
            for (unsigned value = 0; value < nr; ++value) {
                charge();
                auto rr = ranges[value];
                Word lo = (rr.lo - shift) & mask;
                Word hi = (rr.hi - shift) & mask;
                std::size_t left = bound(lo);
                std::size_t right = bound(hi);
                Jet part{};
                for (unsigned degree = 0; degree < kJetSize; ++degree) {
                    part[degree] =
                        (prefix[right][degree] + prime - prefix[left][degree] +
                         (lo >= hi ? prefix[block_size][degree] : 0)) %
                        prime;
                }
                charge(kJetSize);
                for (unsigned degree = 0; degree < kJetSize; ++degree) {
                    for (unsigned order = 0; order <= degree; ++order) {
                        output[rr.face][degree] = static_cast<std::uint32_t>(
                            (output[rr.face][degree] +
                             (Word(top[order]) * part[degree - order])) %
                            prime);
                    }
                }
            }
            qt = mul(qt, step, mask);
        }
    }
};
} // namespace pow5_faces_detail
static bool parse_pow5_args(
    PyObject *args,
    unsigned long long (&right)[pow5_faces_detail::kArgumentCount]) {
    if (PyTuple_GET_SIZE(args) != pow5_faces_detail::kArgumentCount) {
        PyErr_SetString(PyExc_TypeError, "expected eight Pow5 face arguments");
        return false;
    }
    for (int idx = 0; idx < pow5_faces_detail::kArgumentCount; ++idx) {
        PyObject *value = PyTuple_GetItem(args, idx);
        if (!PyLong_CheckExact(value)) {
            PyErr_SetString(PyExc_TypeError,
                            "expected exact integer arguments");
            return false;
        }
        if (idx == 3) {
            long tick = PyLong_AsLong(value);
            if (PyErr_Occurred() != nullptr) {
                return false;
            }
            if (tick < -1 || tick > pow5_faces_detail::kMaxFace) {
                PyErr_SetString(PyExc_ValueError, "invalid target");
                return false;
            }
            right[idx] = static_cast<pow5_faces_detail::Word>(tick) + 1U;
        } else {
            right[idx] = PyLong_AsUnsignedLongLong(value);
            if (PyErr_Occurred() != nullptr) {
                return false;
            }
        }
    }
    return true;
}
static PyObject *pow5_faces(PyObject * /*unused*/, PyObject *args) {
    unsigned long long right[pow5_faces_detail::kArgumentCount];
    if (!parse_pow5_args(args, right)) {
        return nullptr;
    }
    unsigned precision_bits = unsigned(right[0]);
    unsigned stride_bits = unsigned(right[1]);
    unsigned mode = unsigned(right[4]);
    unsigned log_block = unsigned(right[pow5_faces_detail::kLogBlockIndex]);
    int target = int(right[3]) - 1;
    if (precision_bits < 3 ||
        precision_bits > pow5_faces_detail::kMaxPrecision || stride_bits < 2 ||
        stride_bits >= precision_bits || right[2] < precision_bits ||
        (mode != 1 && mode != 2) || log_block > precision_bits - stride_bits ||
        (right[pow5_faces_detail::kWorkIndex] == 0U) ||
        right[pow5_faces_detail::kWorkIndex] > pow5_faces_detail::kMaxWork ||
        (right[pow5_faces_detail::kBytesIndex] == 0U) ||
        right[pow5_faces_detail::kBytesIndex] > pow5_faces_detail::kMaxBytes ||
        right[0] != precision_bits || right[1] != stride_bits ||
        right[4] != mode ||
        right[pow5_faces_detail::kLogBlockIndex] != log_block) {
        PyErr_SetString(PyExc_ValueError, "invalid Pow5 face bounds");
        return nullptr;
    }
    try {
        pow5_faces_detail::Engine engine({
            precision_bits,
            stride_bits,
            right[2],
            target,
            mode,
            log_block,
            right[pow5_faces_detail::kWorkIndex],
            right[pow5_faces_detail::kBytesIndex],
        });
        engine.make_ranges();
        if (mode == 1) {
            engine.additive();
        } else {
            engine.inverted();
        }
        PyObject *out = PyTuple_New(pow5_faces_detail::kResultItems);
        if (out == nullptr) {
            return nullptr;
        }
        unsigned idx = 0;
        for (const auto &face : engine.output) {
            for (auto value : face) {
                PyObject *item = PyLong_FromUnsignedLong(value);
                if (item == nullptr) {
                    Py_DECREF(out);
                    return nullptr;
                }
                PyTuple_SET_ITEM(out, idx++, item);
            }
        }
        PyObject *work = PyLong_FromUnsignedLongLong(engine.work);
        PyObject *bytes = PyLong_FromUnsignedLongLong(engine.bytes);
        if ((work == nullptr) || (bytes == nullptr)) {
            Py_XDECREF(work);
            Py_XDECREF(bytes);
            Py_DECREF(out);
            return nullptr;
        }
        PyTuple_SET_ITEM(out, idx++, work);
        PyTuple_SET_ITEM(out, idx, bytes);
        return out;
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &engine) {
        PyErr_SetString(PyExc_ValueError, engine.what());
        return nullptr;
    }
}
#endif

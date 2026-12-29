#include "antihydra_leaf.hpp"
#include "../native_common/python_unsigned_limbs.hpp"
#include "../native_common/unsigned_limbs.hpp"
#include <Python.h>
#if PY_VERSION_HEX >= 0x030D0000
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>

namespace {
constexpr int leaf_ticks = 8;
constexpr int max_ticks = 128;
constexpr std::uint32_t leaf_gain = 6561;
using Limbs = number_compiler::native::Limbs<4>;
using number_compiler::native::limb_width_bits;
constexpr unsigned response_count = 1U << static_cast<unsigned>(leaf_ticks);
constexpr int precision = static_cast<int>(Limbs{}.size() * limb_width_bits);

struct Leaf {
    std::uint32_t bias = 0;
    int delta = 0;
    int minimum = 0;
    int odd = 0;
};

constexpr auto carry_sheet() {
    std::array<Leaf, response_count> sheet{};
    for (std::uint32_t inlet = 0; inlet < sheet.size(); ++inlet) {
        auto &leaf = sheet[inlet];
        leaf.bias = inlet;
        for (int tick = 0; tick < leaf_ticks; ++tick) {
            const int parity = static_cast<int>(leaf.bias & 1U);
            leaf.bias = (3U * leaf.bias) >> 1U;
            leaf.delta += 2 - (3 * parity);
            leaf.minimum = std::min(leaf.minimum, leaf.delta);
            leaf.odd += parity;
        }
    }
    return sheet;
}

constexpr auto responses = carry_sheet();

int bits(const Limbs &value) {
    for (std::size_t position = value.size(); position != 0; --position) {
        const auto width = std::bit_width(value[position - 1]);
        if (width != 0U) {
            return static_cast<int>(limb_width_bits * (position - 1)) +
                   static_cast<int>(width);
        }
    }
    return 0;
}

// Apply the bounded low response to the upper quotient in place. The
// unmodified next limb supplies the fractional cut at each word boundary.
struct AffineAction {
    unsigned shift;
    std::uint32_t gain;
    std::uint32_t bias;
};
void advance(Limbs &value, AffineAction action) {
    const auto [shift, gain, bias] = action;
    std::uint64_t carry = bias;
    for (std::size_t limb_index = 0; limb_index < value.size(); ++limb_index) {
        const auto high = limb_index + 1 < value.size()
                              ? value[limb_index + 1]
                                    << (limb_width_bits - shift)
                              : 0U;
        const auto low = (value[limb_index] >> shift) | high;
        value[limb_index] =
            number_compiler::native::multiply_add(low, gain, carry);
    }
}

struct LeafResult {
    int delta = 0;
    int minimum = 0;
    int odd = 0;
    int actions = 0;
    int operand_bits = 0;
};

LeafResult fold_leaf(Limbs &value, int ticks) {
    LeafResult result;
    for (; ticks >= leaf_ticks; ticks -= leaf_ticks) {
        const auto &leaf = responses[value.front() & (response_count - 1U)];
        const int old_bits = bits(value);
        advance(value, {leaf_ticks, leaf_gain, leaf.bias});
        result.minimum = std::min(result.minimum, result.delta + leaf.minimum);
        result.delta += leaf.delta;
        result.odd += leaf.odd;
        result.operand_bits += old_bits + bits(value) + leaf_ticks;
        ++result.actions;
    }
    for (; ticks > 0; --ticks) {
        const auto parity = static_cast<std::uint32_t>(value.front() & 1U);
        advance(value, {1, 3, parity});
        result.delta += 2 - (3 * static_cast<int>(parity));
        result.minimum = std::min(result.minimum, result.delta);
        result.odd += static_cast<int>(parity);
        result.operand_bits += bits(value) + 1;
    }
    return result;
}
} // namespace

PyObject *number_compiler::antihydra_leaf(PyObject * /*self*/, PyObject *args) {
    if constexpr (std::endian::native != std::endian::little) {
        return Py_NewRef(Py_None);
    }
    PyObject *source = nullptr;
    PyObject *horizon = nullptr;
    if (PyArg_ParseTuple(args, "OO", &source, &horizon) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(source) || !PyLong_CheckExact(horizon)) {
        PyErr_SetString(PyExc_TypeError,
                        "leaf source and horizon must be exact integers");
        return nullptr;
    }
    const auto ticks = PyLong_AsLong(horizon);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (ticks < 0 || ticks > max_ticks) {
        PyErr_SetString(PyExc_ValueError,
                        "native leaf horizon exceeds its bound");
        return nullptr;
    }
    Limbs value{};
    const auto bytes =
        number_compiler::native::read_unsigned_limbs(source, value);
    if (bytes < 0) {
        return nullptr;
    }
    // One physical return increases the bit length by at most one.
    if (bytes > static_cast<Py_ssize_t>(sizeof(value)) ||
        bits(value) + ticks > precision) {
        PyErr_SetString(PyExc_ValueError,
                        "native leaf source exceeds fixed precision");
        return nullptr;
    }
    // Each return grows by at most one bit, so the admission bound above
    // guarantees that the in-place multiply cannot discard a high carry.
    const auto result = fold_leaf(value, static_cast<int>(ticks));
    PyObject *endpoint = number_compiler::native::write_unsigned_limbs(value);
    if (endpoint == nullptr) {
        return nullptr;
    }
    return Py_BuildValue("Niiiii", endpoint, result.delta, result.minimum,
                         result.odd, result.actions, result.operand_bits);
}
#endif

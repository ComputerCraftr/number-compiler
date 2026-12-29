#include "paired_boolean_action.hpp"
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <functional>
#include <iostream>
#include <random>
#include <string>
#include <vector>

constexpr int decimal_radix = 10;
constexpr unsigned decimal_radix_u = 10U;
constexpr unsigned max_random_width = 5U;
constexpr int decimal_five_multiplier = 5;
constexpr unsigned joint_seed = 1171U;
constexpr unsigned hit_seed = 171U;
constexpr int random_trials = 400;
constexpr unsigned power_exponent = 60U;

static std::mt19937 seeded_engine(std::mt19937::result_type seed) {
    return std::mt19937(seed);
}

namespace paired = reflected_multiply::paired;
using paired::Bank;
using paired::cyclic;
using paired::FirstHit;
using paired::Guarded;
using paired::Joint;
using paired::Matrix;

constexpr std::size_t as_index(int value) {
    return static_cast<std::size_t>(value);
}

template <int M>
void check_cyclic_word(const std::string &word, std::size_t &marks) {
    constexpr int radix_value = 10 / M;
    constexpr int dimension_value = M * M;
    const int lower_w = static_cast<int>(word.size());
    auto result = cyclic<M>(word);
    std::vector<int> lower_y(as_index(lower_w));
    for (int lower_i = 0; lower_i < lower_w; ++lower_i) {
        lower_y[as_index(lower_i)] =
            (M * ((word[as_index(lower_i)] - '0') % radix_value)) +
            ((word[as_index((lower_i + 1) % lower_w)] - '0') / radix_value);
    }
    for (int lower_i = 0; lower_i < lower_w; ++lower_i) {
        int lower_p =
            (M * (lower_y[as_index((lower_i + lower_w - 1) % lower_w)] /
                  radix_value)) +
            ((word[as_index(lower_i)] - '0') / radix_value);
        int lower_q =
            (M * (lower_y[as_index(lower_i)] / radix_value)) +
            ((word[as_index((lower_i + 1) % lower_w)] - '0') / radix_value);
        int output = (M * (lower_y[as_index(lower_i)] % radix_value)) +
                     (lower_y[as_index((lower_i + lower_w - 1) % lower_w)] /
                      radix_value);
        assert(result.ports[as_index(lower_i)] ==
               (lower_p * dimension_value) + lower_q);
        assert(result.next[as_index((lower_i + 1) % lower_w)] - '0' == output);
        ++marks;
    }
}
template <int M>
void check_open_word(const std::string &word, std::size_t &open) {
    constexpr int radix_value = 10 / M;
    constexpr int dimension_value = M * M;
    const int lower_w = static_cast<int>(word.size());
    std::vector<int> lower_y(as_index(lower_w));
    // Arbitrary open external carry pair, not a cyclic projection.
    auto all = Matrix<as_index(dimension_value)>::identity();
    for (char lower_c : word) {
        all = all * Bank<M>::digit(lower_c - '0');
    }
    for (int lower_l = 0; lower_l < M; ++lower_l) {
        for (int lower_r = 0; lower_r < M; ++lower_r) {
            int num = 0;
            for (int lower_b = 0; lower_b < M; ++lower_b) {
                for (int lower_a = 0; lower_a < M; ++lower_a) {
                    num += all.has(as_index((lower_l * M) + lower_b),
                                   as_index((lower_a * M) + lower_r));
                }
            }
            assert(num == 1);
            for (int lower_i = 0; lower_i < lower_w; ++lower_i) {
                lower_y[as_index(lower_i)] =
                    (M * ((word[as_index(lower_i)] - '0') % radix_value)) +
                    (lower_i + 1 < lower_w
                         ? (word[as_index(lower_i + 1)] - '0') / radix_value
                         : lower_r);
            }
            assert(all.has(
                as_index((lower_l * M) +
                         ((word[as_index(0)] - '0') / radix_value)),
                as_index(((lower_y.back() / radix_value) * M) + lower_r)));
            ++open;
        }
    }
}
template <int M> void local_controls() {
    const auto &bank = paired::bank<M>;
    for (std::size_t lower_a = 0; lower_a < bank.size; ++lower_a) {
        for (std::size_t lower_b = 0; lower_b < bank.size; ++lower_b) {
            assert(bank.matrices[bank.product[lower_a][lower_b]] ==
                   bank.matrices[lower_a] * bank.matrices[lower_b]);
        }
    }
    std::size_t words = 0;
    std::size_t marks = 0;
    std::size_t open = 0;
    for (int lower_w = 1, limit = decimal_radix; lower_w <= 4;
         ++lower_w, limit *= decimal_radix) {
        for (int lower_x = 0; lower_x < limit; ++lower_x) {
            std::string word(as_index(lower_w), '0');
            int lower_k = lower_x;
            for (auto &lower_d : word) {
                lower_d =
                    static_cast<char>(lower_d + (lower_k % decimal_radix));
                lower_k /= decimal_radix;
            }
            check_cyclic_word<M>(word, marks);
            ++words;
            if (lower_w <= 3) {
                check_open_word<M>(word, open);
            }
        }
    }
    std::cout << M << " cyclic words " << words << ", joint marks " << marks
              << ", open inlets " << open << "\n";
}
// Exact joint support through an arbitrary receiving relation; the scalar
// control enumerates only the finite external pair, never a temporal path.
template <int M>
bool invented_labels(const Matrix<as_index(M *M)> &actual, int digit) {
    constexpr int dimension_value = M * M;
    unsigned left = 0;
    unsigned right = 0;
    unsigned output = 0;
    for (int lower_p = 0; lower_p < dimension_value; ++lower_p) {
        for (int lower_q = 0; lower_q < dimension_value; ++lower_q) {
            if (actual.has(as_index(lower_p), as_index(lower_q))) {
                left |= 1U << static_cast<unsigned>(lower_p);
                right |= 1U << static_cast<unsigned>(lower_q);
                output |= 1U << static_cast<unsigned>(
                              Bank<M>::joint(digit, lower_p, lower_q).emitted);
            }
        }
    }
    bool extra = false;
    for (int lower_p = 0; lower_p < dimension_value; ++lower_p) {
        for (int lower_q = 0; lower_q < dimension_value; ++lower_q) {
            if ((left & (1U << static_cast<unsigned>(lower_p))) &&
                (right & (1U << static_cast<unsigned>(lower_q))) &&
                (output &
                 (1U << static_cast<unsigned>(
                      Bank<M>::joint(digit, lower_p, lower_q).emitted))) &&
                !actual.has(as_index(lower_p), as_index(lower_q))) {
                extra = true;
            }
        }
    }
    return extra;
}
template <int M> struct JointInputs {
    const std::vector<int> &lower_d;
    std::vector<int> &lower_y;
    const Matrix<as_index(M *M)> &context;
    int lower_w;
    int lower_i;
};
template <int M> Matrix<as_index(M *M)> expected_joint(JointInputs<M> inputs) {
    const auto &[lower_d, lower_y, context, lower_w, lower_i] = inputs;
    constexpr int radix_value = 10 / M;
    Matrix<as_index(M * M)> expected;
    for (int lower_l = 0; lower_l < M; ++lower_l) {
        for (int lower_r = 0; lower_r < M; ++lower_r) {
            for (int lower_j = 0; lower_j < lower_w; ++lower_j) {
                lower_y[as_index(lower_j)] =
                    (M * (lower_d[as_index(lower_j)] % radix_value)) +
                    (lower_j + 1 < lower_w
                         ? lower_d[as_index(lower_j + 1)] / radix_value
                         : lower_r);
            }
            if (!context.has(
                    as_index((lower_l * M) +
                             (lower_d[as_index(0)] / radix_value)),
                    as_index(((lower_y.back() / radix_value) * M) + lower_r))) {
                continue;
            }
            int lower_p =
                (M * (lower_i ? lower_y[as_index(lower_i - 1)] / radix_value
                              : lower_l)) +
                (lower_d[as_index(lower_i)] / radix_value);
            int lower_q = (M * (lower_y[as_index(lower_i)] / radix_value)) +
                          (lower_i + 1 < lower_w
                               ? lower_d[as_index(lower_i + 1)] / radix_value
                               : lower_r);
            expected.set(as_index(lower_p), as_index(lower_q));
        }
    }
    return expected;
}
template <int M> bool joint_trial(std::mt19937 &rng) {
    constexpr int dimension_value = M * M;
    int lower_w = 1 + static_cast<int>(rng() % max_random_width);
    int lower_i = static_cast<int>(rng() % static_cast<unsigned>(lower_w));
    std::vector<int> lower_d(as_index(lower_w));
    std::vector<int> lower_y(as_index(lower_w));
    for (auto &lower_v : lower_d) {
        lower_v = static_cast<int>(rng() % decimal_radix_u);
    }
    auto pre = Matrix<as_index(dimension_value)>::identity();
    auto post = pre;
    for (int lower_j = 0; lower_j < lower_i; ++lower_j) {
        pre = pre * Bank<M>::digit(lower_d[as_index(lower_j)]);
    }
    for (int lower_j = lower_i + 1; lower_j < lower_w; ++lower_j) {
        post = post * Bank<M>::digit(lower_d[as_index(lower_j)]);
    }
    Matrix<as_index(dimension_value)> context;
    for (int lower_p = 0; lower_p < dimension_value; ++lower_p) {
        for (int lower_q = 0; lower_q < dimension_value; ++lower_q) {
            if (rng() % 2) {
                context.set(as_index(lower_p), as_index(lower_q));
            }
        }
    }
    const auto expected =
        expected_joint<M>({lower_d, lower_y, context, lower_w, lower_i});
    auto actual =
        paired::bank<M>.support(lower_d[as_index(lower_i)],
                                pre.transpose() * context * post.transpose());
    assert(actual == expected);
    return invented_labels<M>(actual, lower_d[as_index(lower_i)]);
}
struct JointTriple {
    const Joint &a;
    const Joint &b;
    const Joint &c;
};
static bool product_match(JointTriple triple) {
    const auto &[lower_a, lower_b, lower_c] = triple;
    return lower_c != lower_a && lower_c != lower_b &&
           (lower_c.digit == lower_a.digit || lower_c.digit == lower_b.digit) &&
           (lower_c.left == lower_a.left || lower_c.left == lower_b.left) &&
           (lower_c.right == lower_a.right || lower_c.right == lower_b.right) &&
           (lower_c.emitted == lower_a.emitted ||
            lower_c.emitted == lower_b.emitted);
}
static bool has_ambiguous_witness(const std::vector<Joint> &all) {
    for (const auto &lower_a : all) {
        for (const auto &lower_b : all) {
            if (lower_a.digit == lower_b.digit) {
                continue;
            }
            for (const auto &lower_c : all) {
                if (product_match({lower_a, lower_b, lower_c})) {
                    return true;
                }
            }
        }
    }
    return false;
}
template <int M> void ambiguous_witness() {
    constexpr int dimension_value = M * M;
    std::vector<Joint> all;
    for (int lower_d = 0; lower_d < decimal_radix; ++lower_d) {
        for (int lower_p = 0; lower_p < dimension_value; ++lower_p) {
            for (int lower_q = 0; lower_q < dimension_value; ++lower_q) {
                if (Bank<M>::digit(lower_d).has(as_index(lower_p),
                                                as_index(lower_q))) {
                    all.push_back(Bank<M>::joint(lower_d, lower_p, lower_q));
                }
            }
        }
    }
    const bool witness = has_ambiguous_witness(all);
    assert(witness);
}
template <int M> void joint_context_controls() {
    auto rng = seeded_engine(joint_seed + static_cast<unsigned>(M));
    unsigned invented = 0;
    for (int trial = 0; trial < random_trials; ++trial) {
        invented += static_cast<unsigned>(joint_trial<M>(rng));
    }
    // For one fixed digit, emitted digit can itself distinguish the two
    // incoming bits (notably x2). Do not require a spurious marginal
    // tuple in every fixed-source control.
    std::cout
        << M
        << " joint receiving contexts 400, independent masks invent labels in "
        << invented << "\n";
    // With ambiguous source classes, independent output and carry masks
    // also lose correlations across distinct source digits. Find a valid
    // third edge in the product of two admitted marks' projections.
    ambiguous_witness<M>();
}

struct Walk {
    int tick;
    std::size_t position;
    std::uint64_t hit;
};
struct PathResult {
    bool admitted;
    bool safe;
    std::uint64_t first;
    std::uint64_t last;
};
static void record_terminal(const Matrix<3> &context_value, std::size_t lower_p,
                            Walk state, PathResult &outcome) {
    if (!context_value.has(lower_p, state.position)) {
        return;
    }
    outcome.admitted = true;
    if (state.hit == 0) {
        outcome.safe = true;
    } else {
        outcome.first = outcome.first != 0U ? std::min(outcome.first, state.hit)
                                            : state.hit;
        outcome.last = std::max(outcome.last, state.hit);
    }
}
static PathResult check_paths(const std::vector<Guarded<3>> &layers,
                              const Matrix<3> &context_value, int length) {
    constexpr std::size_t dimension_value = 3;
    PathResult outcome{};
    for (std::size_t lower_p = 0; lower_p < dimension_value; ++lower_p) {
        std::function<void(Walk)> dfs;
        dfs = [&](Walk state) {
            const auto [lower_t, lower_q, hit] = state;
            if (lower_t == length) {
                record_terminal(context_value, lower_p, state, outcome);
                return;
            }
            for (std::size_t lower_r = 0; lower_r < dimension_value;
                 ++lower_r) {
                if (layers[as_index(lower_t)].safe.has(lower_q, lower_r)) {
                    dfs({lower_t + 1, lower_r, hit});
                }
                if (layers[as_index(lower_t)].broken.has(lower_q, lower_r)) {
                    dfs({
                        lower_t + 1,
                        lower_r,
                        hit ? hit : static_cast<std::uint64_t>(lower_t + 1),
                    });
                }
            }
        };
        dfs({0, lower_p, 0});
    }
    return outcome;
}
struct HitCounts {
    unsigned split = 0;
    unsigned overlap = 0;
};
static Matrix<3> random_context(std::mt19937 &rng) {
    constexpr std::size_t dimension_value = 3;
    Matrix<as_index(dimension_value)> context_value;
    for (std::size_t lower_i = 0; lower_i < dimension_value; ++lower_i) {
        for (std::size_t lower_j = 0; lower_j < dimension_value; ++lower_j) {
            if ((rng() % 2) != 0U) {
                context_value.set(lower_i, lower_j);
            }
        }
    }
    return context_value;
}
static void first_hit_trial(std::mt19937 &rng, HitCounts &counts) {
    constexpr std::size_t dimension_value = 3;
    auto &[split, overlap] = counts;
    const int length = 1 + static_cast<int>(rng() % 5U);
    std::vector<Guarded<dimension_value>> layers(as_index(length));
    for (auto &lower_g : layers) {
        for (std::size_t lower_i = 0; lower_i < dimension_value; ++lower_i) {
            for (std::size_t lower_j = 0; lower_j < dimension_value;
                 ++lower_j) {
                unsigned lower_v = (rng() % 4U);
                if ((lower_v & 1U) != 0) {
                    lower_g.safe.set(lower_i, lower_j);
                }
                if ((lower_v & 2U) != 0) {
                    lower_g.broken.set(lower_i, lower_j);
                }
            }
        }
        lower_g.all = lower_g.safe | lower_g.broken;
    }
    FirstHit<dimension_value> lower_a;
    for (const auto &lower_g : layers) {
        lower_a = lower_a * FirstHit<dimension_value>::leaf(lower_g);
    }
    const auto context_value = random_context(rng);
    const auto [admitted, safe, first, last] =
        check_paths(layers, context_value, length);
    const auto got = lower_a.read(context_value);
    assert(got.admitted == admitted && got.survives == safe);
    assert(got.possible == first &&
           got.unavoidable == (admitted && !safe ? last : 0));
    split += static_cast<unsigned int>(got.possible != got.unavoidable);
    for (std::size_t lower_i = 0; lower_i < dimension_value; ++lower_i) {
        overlap += static_cast<unsigned int>(
            (lower_a.relation.safe.rows[lower_i] &
             lower_a.relation.broken.rows[lower_i]) != 0);
    }
}
static void first_hit_controls() {
    auto rng = seeded_engine(hit_seed);
    HitCounts counts;
    const auto &[split, overlap] = counts;
    for (int trial = 0; trial < random_trials; ++trial) {
        first_hit_trial(rng, counts);
    }
    Guarded<3> lower_g;
    lower_g.safe.set(as_index(0), as_index(0));
    lower_g.broken.set(as_index(0), as_index(1));
    lower_g.safe.set(as_index(1), as_index(2));
    lower_g.safe.set(as_index(2), as_index(2));
    lower_g.all = lower_g.safe | lower_g.broken;
    Matrix<3> context_value;
    context_value.set(as_index(0), as_index(0));
    context_value.set(as_index(0), as_index(2));
    auto huge = FirstHit<3>::leaf(lower_g)
                    .power(std::uint64_t{1} << power_exponent)
                    .read(context_value);
    assert(huge.admitted && huge.survives && huge.possible == 1 &&
           !huge.unavoidable);
    std::cout << "400 marked first-hit comparisons, " << split
              << " distinct possible/unavoidable, " << overlap
              << " overlapping safe/broken rows\n";
}
static void run_controls() {
    local_controls<2>();
    local_controls<decimal_five_multiplier>();
    joint_context_controls<2>();
    joint_context_controls<decimal_five_multiplier>();
    first_hit_controls();
}

int main() {
    try {
        run_controls();
        return 0;
    } catch (const std::exception &error) {
        std::cerr << error.what() << "\n";
        return 1;
    }
}

// Independent exact geometry oracle for the production D4 receiver.
#include "reflected_multiply_engine.hpp"
#include "spatial_boundary_action.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

static std::mt19937 seeded_engine(std::mt19937::result_type seed) {
    return std::mt19937(seed);
}

namespace sp = reflected_multiply::spatial;
constexpr int kFiveMultiplier = 5;
constexpr int kMaximumRandomSide = 7;
constexpr int kRandomCases = 1000;
constexpr unsigned kRandomSeed = 196U;
constexpr int kOrbitSquareSide = 5;
constexpr int kOrbitBankCapacity = 8192;
constexpr int kOrientations = 8;
constexpr int kBankCapacitySlack = 20000;
constexpr int kRadix = 10;
constexpr int kMaximumSquareSide = 5;
constexpr unsigned kRankShift = 16U;

using Digits = std::vector<int>;
static void check(bool valid, const char *message) {
    if (!valid) {
        throw std::runtime_error(message);
    }
}
static std::uint32_t pack_ranks(int east, int north) {
    return static_cast<std::uint32_t>(east) |
           (static_cast<std::uint32_t>(north) << kRankShift);
}
struct LiteralInput {
    int width;
    int height;
    int chart;
    int west;
    int south;
};
static Digits literal(LiteralInput input) {
    auto [width, height, chart, west, south] = input;
    const int multiplier = chart < 2 ? 2 : 5;
    const int base = 10 / multiplier;
    std::vector<int> row(static_cast<std::size_t>(width));
    std::vector<int> inlet(static_cast<std::size_t>(height));
    for (int lower_x = 0; lower_x < width; ++lower_x) {
        int radix = (((chart + lower_x) % 2) != 0) ? base : multiplier;
        row[static_cast<std::size_t>(lower_x)] = south % radix;
        south /= radix;
    }
    for (int lower_y = 0; lower_y < height; ++lower_y) {
        int radix = (((chart + lower_y) % 2) != 0) ? multiplier : base;
        inlet[static_cast<std::size_t>(lower_y)] = west % radix;
        west /= radix;
    }
    Digits result(static_cast<std::size_t>(width) *
                  static_cast<std::size_t>(height));
    for (int lower_y = 0; lower_y < height; ++lower_y) {
        int carry = inlet[static_cast<std::size_t>(lower_y)];
        for (int lower_x = 0; lower_x < width; ++lower_x) {
            const bool odd = ((chart + lower_x + lower_y) % 2) != 0;
            const int digit =
                odd ? (multiplier * row[static_cast<std::size_t>(lower_x)]) +
                          carry
                    : (multiplier * carry) +
                          row[static_cast<std::size_t>(lower_x)];
            result[(static_cast<std::size_t>(lower_y) *
                    static_cast<std::size_t>(width)) +
                   static_cast<std::size_t>(lower_x)] = digit;
            carry = odd ? digit % base : digit / base;
            row[static_cast<std::size_t>(lower_x)] =
                odd ? digit / base : digit % base;
        }
    }
    return result;
}
struct RotateInput {
    Digits value;
    int width;
    int height;
    int orientation;
};
static Digits rotate(RotateInput input) {
    auto &value = input.value;
    auto width = input.width;
    auto height = input.height;
    auto orientation = input.orientation;
    if (orientation % kOrientations >= 4) {
        for (int lower_y = 0; lower_y < height; ++lower_y) {
            std::reverse(
                value.begin() + static_cast<std::ptrdiff_t>(lower_y) * width,
                value.begin() +
                    (static_cast<std::ptrdiff_t>(lower_y) + 1) * width);
        }
    }
    for (int turn = 0; turn < (orientation % 4); ++turn) {
        Digits next(value.size());
        for (int lower_y = 0; lower_y < height; ++lower_y) {
            for (int lower_x = 0; lower_x < width; ++lower_x) {
                next[(static_cast<std::size_t>(lower_x) *
                      static_cast<std::size_t>(height)) +
                     static_cast<std::size_t>(height - 1 - lower_y)] =
                    value[(static_cast<std::size_t>(lower_y) *
                           static_cast<std::size_t>(width)) +
                          static_cast<std::size_t>(lower_x)];
            }
        }
        value.swap(next);
        std::swap(width, height);
    }
    return std::move(input.value);
}
struct Faces {
    bool legal = true;
    int west = 0, south = 0, east = 0, north = 0;
};
struct DecodeInput {
    const Digits &digits;
    int width;
    int height;
    int chart;
};
static Faces decode(DecodeInput input) {
    const auto &[digits, width, height, chart] = input;
    const int multiplier = chart < 2 ? 2 : 5;
    const int base = 10 / multiplier;
    auto ports = [&](int lower_x, int lower_y) {
        int digit = digits[(static_cast<std::size_t>(lower_y) *
                            static_cast<std::size_t>(width)) +
                           static_cast<std::size_t>(lower_x)];
        return ((chart + lower_x + lower_y) % 2)
                   ? std::array{digit % multiplier, digit / multiplier,
                                digit % base, digit / base,}
                   : std::array{digit / multiplier, digit % multiplier,
                                digit / base, digit % base,};
    };
    Faces result;
    int wf = 1;
    int sf = 1;
    int ef = 1;
    int nf = 1;
    for (int lower_y = 0; lower_y < height; ++lower_y) {
        bool odd = ((chart + lower_y) % 2) != 0;
        result.west += wf * ports(0, lower_y)[0];
        wf *= odd ? multiplier : base;
        odd = (((chart + lower_y + width - 1) % 2) != 0);
        result.east += ef * ports(width - 1, lower_y)[2];
        ef *= odd ? base : multiplier;
    }
    for (int lower_x = 0; lower_x < width; ++lower_x) {
        bool odd = ((chart + lower_x) % 2) != 0;
        result.south += sf * ports(lower_x, 0)[1];
        sf *= odd ? base : multiplier;
        odd = (((chart + lower_x + height - 1) % 2) != 0);
        result.north += nf * ports(lower_x, height - 1)[3];
        nf *= odd ? multiplier : base;
    }
    for (int lower_y = 0; lower_y < height; ++lower_y) {
        for (int lower_x = 0; lower_x < width; ++lower_x) {
            auto lower_a = ports(lower_x, lower_y);
            if ((lower_x != 0) &&
                ports(lower_x - 1, lower_y)[2] != lower_a[0]) {
                result.legal = false;
            }
            if ((lower_y != 0) &&
                ports(lower_x, lower_y - 1)[3] != lower_a[1]) {
                result.legal = false;
            }
        }
    }
    return result;
}
static std::uint64_t verify(const sp::Summary &summary, const Digits &digits) {
    std::uint64_t legal = 0;
    for (int orientation = 0; orientation < kOrientations; ++orientation) {
        auto transformed =
            rotate({digits, summary.width, summary.height, orientation});
        auto view = sp::orient(summary, orientation);
        for (int chart = 0; chart < 4; ++chart) {
            auto faces = decode({transformed, view.width, view.height, chart});
            check(faces.legal ==
                      bool(view.legal & (1U << static_cast<unsigned>(chart))),
                  "full D4 guard mask");
            if (!faces.legal) {
                continue;
            }
            check(sp::face_rank(view, chart, sp::west) == faces.west, "west");
            check(sp::face_rank(view, chart, sp::south) == faces.south,
                  "south");
            check(sp::face_rank(view, chart, sp::east) == faces.east, "east");
            check(sp::face_rank(view, chart, sp::north) == faces.north,
                  "north");
            ++legal;
        }
    }
    return legal;
}
struct AuditCounts {
    std::uint64_t &inputs;
    std::uint64_t &views;
    std::uint64_t &classes;
};
struct SquareCase {
    int side;
    int chart;
    int west;
    int south;
    sp::Bank &bank;
    std::map<Digits, sp::Key> &ids;
    std::map<sp::Key, Digits> &reverse;
    std::uint64_t &inputs;
    std::uint64_t &views;
};
static void audit_square_case(SquareCase input) {
    const auto &[side, chart, west, south, bank, ids, reverse, inputs, views] =
        input;
    auto digits = literal({side, side, chart, west, south});
    auto response = bank.rectangle(side, side, chart, west, south);
    auto expected = decode({digits, side, side, chart});
    check(expected.legal &&
              response.response == pack_ranks(expected.east, expected.north),
          "endpoint");
    if (side >= 4) {
        check(reflected_multiply::packed_square_response({
                  side,
                  chart < 2 ? 2 : kFiveMultiplier,
                  chart % 2,
                  west,
                  south,
              }) == response.response,
              "packed atlas response");
    }
    views += verify(response.summary, digits);
    auto canonical = digits;
    for (int orientation = 1; orientation < kOrientations; ++orientation) {
        canonical =
            std::min(canonical, rotate({digits, side, side, orientation}));
    }
    auto orbit = sp::orbit(response.summary);
    auto key = orbit.aliases[orbit.minimum].key;
    auto [lower_a, inserted] = ids.emplace(canonical, key);
    check(inserted || lower_a->second == key, "orientation-dependent key");
    auto [lower_b, unique] = reverse.emplace(key, canonical);
    check(unique || lower_b->second == canonical, "spatial ID collision");
    ++inputs;
}
static void audit_squares(AuditCounts counts) {
    const auto &[inputs, views, classes] = counts;
    for (int side = 1; side <= kMaximumSquareSide; ++side) {
        sp::Work work;
        sp::Bank bank((4 * std::size_t(std::pow(kRadix, side))) +
                          kBankCapacitySlack,
                      work);
        std::map<Digits, sp::Key> ids;
        std::map<sp::Key, Digits> reverse;
        for (int chart = 0; chart < 4; ++chart) {
            for (int west = 0; west < sp::rank_count(chart, sp::west, side);
                 ++west) {
                for (int south = 0;
                     south < sp::rank_count(chart, sp::south, side); ++south) {
                    audit_square_case({
                        side,
                        chart,
                        west,
                        south,
                        bank,
                        ids,
                        reverse,
                        inputs,
                        views,
                    });
                }
            }
        }
        if (side > sp::leaf_side) {
            check(work.owners == ids.size() && (work.refusals == 0U),
                  "duplicate canonical owners");
        }
        classes += ids.size();
        std::cout << side << "," << inputs << "," << views << "," << ids.size()
                  << "\n";
    }
}
static void audit_orbit() {
    {
        sp::Work work;
        sp::Bank bank(kOrbitBankCapacity, work,
                      reflected_multiply::packed_square_response);
        const auto initial = bank.rectangle(5, 5, 0, 0, 1);
        const auto oriented = sp::orbit(initial.summary);
        bool verified = false;
        for (std::size_t index = 0; index < oriented.size; ++index) {
            const auto &view = oriented.aliases[index];
            if (view.orientation == 0 ||
                view.key ==
                    sp::key(kOrbitSquareSide, kOrbitSquareSide, 0, 0, 1)) {
                continue;
            }
            const int west_rank = static_cast<int>(view.key & 65535U);
            const int south_rank = static_cast<int>((view.key >> 16U) & 65535U);
            const int chart = static_cast<int>((view.key >> 32U) & 3U);
            const int width = static_cast<int>((view.key >> 34U) & 15U);
            const int height = static_cast<int>((view.key >> 38U) & 15U);
            const auto joins_before = work.joins;
            const auto leaves_before = work.leaves;
            const auto hits_before = work.hits;
            const auto transformed =
                bank.rectangle(width, height, chart, west_rank, south_rank);
            check(transformed.response == view.response,
                  "transformed root response");
            check(transformed.summary ==
                      sp::orient(initial.summary, view.orientation),
                  "transformed root orientation");
            check(work.hits == hits_before + 1 && work.joins == joins_before &&
                      work.leaves == leaves_before,
                  "transformed root opened children");
            verified = true;
            break;
        }
        check(verified, "missing transformed root control");
        for (int width : {0, 8}) {
            bool rejected = false;
            try {
                static_cast<void>(bank.rectangle(width, 1, 0, 0, 0));
            } catch (const std::invalid_argument &) {
                rejected = true;
            }
            check(rejected, "invalid spatial width");
        }
    }
}
struct RectangleCounts {
    std::uint64_t &rectangular;
    std::uint64_t &refusals;
};
static void audit_rectangles(RectangleCounts counts) {
    const auto &[rectangular, refusals] = counts;
    // Larger rectangles and squares, including a nearly full alias bank.
    auto rng = seeded_engine(kRandomSeed);
    for (std::size_t cap : {1U, 8U, 32U, 256U, 8192U}) {
        sp::Work work;
        sp::Bank bank(cap, work, reflected_multiply::packed_square_response);
        for (int index = 0; index < kRandomCases; ++index) {
            int width = 1 + int(rng() % kMaximumRandomSide);
            int height = 1 + int(rng() % kMaximumRandomSide);
            int chart = int(rng() % 4);
            int west =
                int(rng() % static_cast<std::mt19937::result_type>(
                                sp::rank_count(chart, sp::west, height)));
            int south =
                int(rng() % static_cast<std::mt19937::result_type>(
                                sp::rank_count(chart, sp::south, width)));
            auto digits = literal({width, height, chart, west, south});
            auto result = bank.rectangle(width, height, chart, west, south);
            auto expected = decode({digits, width, height, chart});
            check(result.response == pack_ranks(expected.east, expected.north),
                  "rectangle response");
            verify(result.summary, digits);
            ++rectangular;
            if (width == height) {
                check(bank.square(width, chart < 2 ? 2 : kFiveMultiplier,
                                  chart % 2, west, south) == result.response,
                      "packed refusal");
                if (width >= 4) {
                    check(reflected_multiply::packed_square_response({
                              width,
                              chart < 2 ? 2 : kFiveMultiplier,
                              chart % 2,
                              west,
                              south,
                          }) == result.response,
                          "packed large response");
                }
            }
        }
        check(work.aliases <= cap && work.owners + work.refusals == work.joins,
              "capacity accounting");
        refusals += work.refusals;
    }
}
static int run_controls() {
    std::uint64_t inputs = 0;
    std::uint64_t views = 0;
    std::uint64_t classes = 0;
    audit_squares({inputs, views, classes});
    audit_orbit();
    std::uint64_t rectangular = 0;
    std::uint64_t refusals = 0;
    audit_rectangles({rectangular, refusals});
    std::cout << "total," << inputs << "," << views << "," << classes << ","
              << rectangular << "," << refusals << "\n";
    return 0;
}

int main() {
    try {
        return run_controls();
    } catch (const std::exception &error) {
        std::cerr << error.what() << "\n";
        return 1;
    }
}

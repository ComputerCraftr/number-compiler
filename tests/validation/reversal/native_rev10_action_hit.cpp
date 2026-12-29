#include "dense_digitplanes.hpp"
#include "dense_macro_bank.hpp"

#include <algorithm>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>

template <int M> void check_action() {
    using reflected_multiply::dense::digitplanes;
    using reflected_multiply::dense::MacroWork;
    using reflected_multiply::dense::RawDigits;
    using reflected_multiply::dense::macro_detail::Bank;
    using reflected_multiply::dense::macro_detail::decode;
    using reflected_multiply::dense::macro_detail::encode;
    using reflected_multiply::dense::macro_detail::Port;
    const std::string source = "10293847561029384756102938475612";
    MacroWork work;
    std::uint64_t updates = 0;
    Bank<M> bank(source.size(), false, work, updates);
    const auto root = bank.source(source);
    constexpr int lanes = 7;
    const Port inlet{};
    const auto first = bank.apply(root, inlet, lanes);
    auto expected_state = decode<M>(inlet);
    std::string expected = source;
    for (char &digit : expected) {
        digit = static_cast<char>('0' + digitplanes<M>({
                                            expected_state,
                                            digit - '0',
                                            lanes,
                                            true,
                                            false,
                                        }));
    }
    RawDigits result;
    bank.append_numeric(first.output, result);
    const auto matches_digit = [](std::uint8_t numeric, char literal) {
        return numeric == literal - '0';
    };
    if (!std::ranges::equal(result, expected, matches_digit) ||
        first.outlet != encode<M>(expected_state, lanes)) {
        throw std::runtime_error("action differs from sequential ports");
    }
    const auto joins = work.joins;
    const auto leaves = work.leaves;
    const auto prior = updates;
    const auto second = bank.apply(root, inlet, lanes);
    if (second.output != first.output || second.outlet != first.outlet ||
        work.hits == 0 || work.joins != joins || work.leaves != leaves ||
        updates != prior) {
        throw std::runtime_error("complete hit opened a child or leaf");
    }
    Port changed{};
    changed[0] = 1;
    const auto alternate = bank.apply(root, changed, lanes);
    auto alternate_state = decode<M>(changed);
    expected = source;
    for (char &digit : expected) {
        digit = static_cast<char>('0' + digitplanes<M>({
                                            alternate_state,
                                            digit - '0',
                                            lanes,
                                            true,
                                            false,
                                        }));
    }
    result.clear();
    bank.append_numeric(alternate.output, result);
    if (!std::ranges::equal(result, expected, matches_digit) ||
        alternate.outlet != encode<M>(alternate_state, lanes) ||
        work.joins == joins || work.leaves == leaves) {
        throw std::runtime_error("changed inlet did not issue its own action");
    }
}

int main() try {
    check_action<2>();
    constexpr int half_radix = 5;
    check_action<half_radix>();
    std::cout << "complete actions preserve ports and skip descendants\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}

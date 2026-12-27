"""Exact binary phase controls use the real rational reverse-add owner."""

from fractions import Fraction

from number_compiler.api.number_api import NumberCompiler


def _reverse_width(value: int, width: int) -> int:
    result = 0
    for _ in range(width):
        result = 2 * result + value % 2
        value //= 2
    return result


def _actual(compiler: NumberCompiler, seed: Fraction, ticks: int) -> Fraction:
    return compiler.nth_rational_reverse_add(
        seed, ticks, 2, max_steps=4, max_state_bits=256
    )


def test_binary_two_sided_periodic_approximants() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for n in range(1, 6):
        base = 2**n
        for prefix in range(base):
            reflected = _reverse_width(prefix, n)
            complement = Fraction(base * prefix + base - 1 - reflected, base**2 - 1)
            source = 1 + complement
            assert Fraction(prefix, base) <= complement < Fraction(prefix + 1, base)
            assert _actual(compiler, source, 1) == 3 - complement
            assert _actual(compiler, source, 2) == 3 * source

            denominator = 2 * base**2 - 1
            fraction = Fraction(2 * base * prefix, denominator)
            backward = Fraction(reflected, denominator)
            assert fraction + 2 * backward < 1
            if prefix == 0:
                assert _actual(compiler, Fraction(1), 1) == 2
                continue
            source = 1 + fraction
            assert Fraction(prefix, base) <= fraction < Fraction(prefix + 1, base)
            assert _actual(compiler, source, 1) == source + 2 * backward
            assert _actual(compiler, source, 2) == 1 + 2 * fraction + 4 * backward


def test_binary_complement_next_tick_reissues_marker_and_phase() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert [_actual(compiler, Fraction(6, 5), t) for t in range(4)] == [
        Fraction(6, 5),
        Fraction(14, 5),
        Fraction(18, 5),
        Fraction(6),
    ]
    assert [_actual(compiler, Fraction(4, 3), t) for t in range(4)] == [
        Fraction(4, 3),
        Fraction(8, 3),
        Fraction(4),
        Fraction(5),
    ]

# Octal XOR reversal

## One tick

Write the octal digits backwards, drop any zeros now at the front, and
multiply by 2 in `xor2rev8` or by 3 in `xor3rev8`. Flip the original
number's bits wherever the product has a set bit. For example, the octal
value `10` reverses to `1`. In `xor3rev8` the product is `3`, and
flipping those bits gives `13`. The following tick gives `100`.

- [CLI examples](../cli.md#octal-xor-reversal) show a whole value and an indexed band.
- [Seed 1 with multiplier 2](#seed-1-with-multiplier-2) explains how to find a digit in the dense orbit.
- [Protected words with multiplier 3](#protected-words-with-multiplier-3) gives a sparse example and its source guard.

## Seed 1 with multiplier 2

The initial octal values are `1, 3, 5, 17, 175`. From `17` onward
each tick adds an octal column. If the three bit planes are (A,B,C)
in increasing bit weight, then (A+C=zB) from tick 2 onward, where
(z) shifts a plane one octal place and addition is XOR. This cancels
one part of the reflection action and gives a fourth-order recurrence.

The digit reader uses the parity of the time and the position at each
step to reduce the coefficient question to a smaller one. The finite
graph has 89 reachable states and the same number after minimization.
Seed 3 starts at tick 1 of the same orbit. Other nonzero seeds use
bounded exact evolution.
[Cartier source action](../../src/number_compiler/sequences/xor_rev8/cartier.py) ·
[Independent digit and seam controls](../../tests/sequences/xor_rev8/test_cartier.py)

## Protected words with multiplier 3

Seed 1 starts `1, 2, 4, 10, 13, 100, 103` in octal. After startup, two
ticks shift the single high digit one column to the left. The intervening
tick writes a `3` in the units column.

The same translation applies to a high word with digits `0`, `1`, and
`2` when adjacent digits share no set bits. The first and last digits
must be nonzero, and the zero gap below the word must be at least as
long as the word. For example, octal `1210100000` becomes
`12101000000` in two ticks. In the intervening tick the low end holds
three times the reversed high word. On the next tick that low part
cancels, and (3^2=8+1) supplies the shifted high word. Each band reads
only the requested parts of the high word, gap and correction.

The dense seed-3 orbit has a bounded exact fallback. A scalable quotient
for that orbit remains open.
[Translation source action](../../src/number_compiler/sequences/xor_rev8/translation.py) ·
[Literal translation controls](../../tests/sequences/xor_rev8/test_translation.py)

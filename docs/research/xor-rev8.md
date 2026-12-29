# Octal XOR reversal

## One tick

Write the octal digits backwards, drop any zeros now at the front, and
multiply by 2 in `xor2rev8` or by 3 in `xor3rev8`. Flip the original
number's bits wherever the product has a set bit. For example, the octal
value `10` reverses to `1`. In `xor3rev8` the product is `3`, and
flipping those bits gives `13`. The following tick gives `100`.

- [CLI examples](../cli-reversal.md#octal-xor-reversal) show a whole value and an indexed band.
- [Seed 1 with multiplier 2](#seed-1-with-multiplier-2) explains how to find a digit in the dense orbit.
- [Protected words with multiplier 3](#protected-words-with-multiplier-3) gives a sparse example and its source guard.
- [Ordered spatial rows](#ordered-spatial-rows) explains how a repeated block shares its carry work.

## Ordered spatial rows

When multiplying the reversed word, pass each carry to the next octal
column before flipping the original bits there. For a block of digits,
the action records the output word, the outgoing carry, and where the
last nonzero octal digit lies. Joining two blocks uses the lower
block's outgoing carry as the upper block's incoming carry. Repeating
an identical block follows a finite set of carries, so the repeated
output can stay in a compressed grammar.
[Ordered block proof and exact multiplication law](../../proofs/isabelle/families/xor_rev8/xor_reverse_octal/XOR_Reverse_Octal.thy)

The physical evaluator aligns the reflection to the current width.
It places all high carry digits before normalizing the XOR output.
The next tick uses the resulting width. Consecutive spatial actions
pass the actual output grammar into the next reflection. A distant
temporal jump still needs an authenticated rule for those future
grammars and carries.
[Compressed and physical band controls](../../tests/sequences/xor_rev8/test_spatial_rows.py)

### Why a collision needs both operands

Take the units-first word `101234567525217257`. Its end markers are
`1` and `7`. Keep these markers and separately replace the staircase,
the packet, or both with zeros. At column 9 in the first `xor3rev8`
output, the full word gives 3. Combining the three isolated results
with XOR gives 1. The actual collision depends on how the carry
reaches the packet.
[Same-width collision controls](../../tests/sequences/xor_rev8/test_spatial_collision_action.py)

### A moving packet through sparse stationary digits

For `xor3rev8`, count columns from a leading `1`. Each `6` moves two columns inward every two ticks, while separated `1`
digits stay at their original offsets from the leading end. A source may
issue several movers when they are at least five columns apart, and its
stationary digits must be at least four columns apart. When a `6`
lands on a `1` the occupied digit is `7`. The odd tick writes a correction
near the units end, and each pair adds an octal column. The exact carry
check uses five neighboring columns. The two halves must stay separated
from startup through the requested tick. This lets the band reader cross
successive contacts without constructing intervening rows.
[Local carry and physical frame](../../src/number_compiler/sequences/xor_rev8/contact.py) ·
[Literal train controls](../../tests/sequences/xor_rev8/test_contact.py)

## Seed 1 with multiplier 2

The initial octal values are `1, 3, 5, 17, 175`. From tick 2, each
subsequent tick adds an octal column. If the three bit planes are `A`, `B`,
and `C` in increasing bit weight, then `A + C = zB` from tick 2 onward,
where `z` shifts a plane one octal place and addition is XOR. This cancels
one part of the reflection action and gives a fourth-order recurrence.

The digit reader uses the parity of the time and the position at each
step to reduce the coefficient question to a smaller one. The finite
graph has 89 reachable states and the same number after minimization.
Seed 3 starts at tick 1 of the same orbit. Other nonzero seeds use
bounded exact evolution.
[Cartier source action](../../src/number_compiler/sequences/xor_rev8/cartier.py) ·
[Independent digit and seam controls](../../tests/sequences/xor_rev8/test_cartier.py)

### Why the bit-plane reduction works

At tick 2 the units digit is `5`. For ticks after that the leading
digit is `1`, and the units digit alternates between `5` and `7`.
Doubling the reversal carries a `1` past the previous high column
because its leading digit is the old units digit. That new `1` survives
the XOR. At the units end, doubling the old leading digit has remainder
`2` modulo 8, both for the initial `5` and the subsequent `1`.
This proves the width and the alternating units digits together.

With the current width fixed, write (p_n) for the physical bit planes
and (q_n) for the same planes reflected within that width. Doubling
rotates the three bit planes and shifts the high plane by one column.
The one-column growth then gives
(p_{n+1}=p_n+M q_n) and (q_{n+1}=N p_n+z q_n), with (M) and (N)
the carry rotors in the two orientations. Eliminating (q_n) gives
(p_{n+2}=(1+z)p_{n+1}+(z+MN)p_n).
The relation (A+C=zB) holds for the first two rows of this recurrence
and its kernel is preserved by (z) and (MN). On that kernel
((MN)^2+zMN+z^2=0), which gives the fourth-order time law.

The first four physical rows and that law determine the numerator (P)
and denominator (Q) used by the reader. In characteristic two,
(Q(u,z)^2=Q(u^2,z^2)). A parity section of (P/Q) therefore changes the
numerator to the same section of (PQ) and keeps (Q). Each transition
consumes one bit of time and one bit of position.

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

### Why the gap guard matters

For a high word (u) with gap (k), the first reversal produces
(R_8(u)). Multiplying by 3 is carry-free on the admitted digits, so
the first tick places (3R_8(u)) in the low block and leaves (u) at
the high end. The gap keeps those blocks disjoint. Reversing the blocks
and multiplying again produces the same low block and a high block
(9u). The low block cancels on the XOR. Since adjacent digits of (u)
share no bits, the sum `9u = u + 8u` equals `u XOR (8u)`. The high block
therefore becomes `8u`. The larger gap satisfies the same guard for the
next pair of ticks.

### Why the dense orbit needs more than its end digits

Pairing each octal column with its mirror gives two ordered carry sweeps.
For example, when a block is split in two, the units-side read passes its
carry from the lower block to the higher one. The reflected read passes its
carry the other way. A width increase by one slides the reflected chart one
column, so an unchanged digit can have a different mirror on the next tick.
[Checked reflected composition and width transport](../../proofs/isabelle/families/xor_rev8/xor_reverse_octal/XOR_Reverse_Octal.thy)

Multiplying a reversed digit by three passes a carry of 0, 1, or 2 to
the next column. Digits 2 and 5 can pass a distinction between incoming
carries. In multiplication order a pair `52` maps carry 0 to 0 and carry
2 to 1. Repeating the pair preserves the distinction between 0 and 1.
[Checked carry-cell and pair equations](../../proofs/isabelle/families/xor_rev8/xor_reverse_octal/XOR_Reverse_Octal.thy)

For example, octal `11052` and `11752` share two digits at each end.
Their first ticks have different widths and their second units digits
are 3 and 2. The same example works with arbitrarily long matching ends
by repeating `1` and `52`. A carry can therefore affect the receiving
chart outside any fixed end sample. In the actual seed-3 orbit, ticks
820 and 822 both shrink from 481 to 480 octal digits, with the same end
digits and outgoing multiplication carry. The leading digit exposed by
the shrink is 1 in one case and 5 in the other. An exact temporal action
needs to issue that newly exposed digit as well as the width and carry.
[Literal and live API controls](../../tests/api/test_xor_rev8.py)

A repeated periodic motif can have exact local returns when both carry
ports close each time. In the physical seed-3 orbit, a one-column pattern
that looks like the periodic `2, 4, 1` rotation receives a different
incoming carry on its second pass. A two-column pattern returns once
after a width change, then changes its second digit when the next growth
bit differs. These examples separate cyclic carry controls from a guarded
physical return.
[Periodic and dense successor controls](../../tests/sequences/xor_rev8/test_reflected_successor.py)

## Two ticks from a rational or root source

For a finite diagnostic use `--xor-cut-places` and JSON output. The CLI checks
the source digits by exact remainders or integer-root brackets, retains the
product overflow and recalculates the integer width after each tick. The
result carries the label `source_authenticated_finite_cut_only`. At a carry
boundary the default is refusal. With `--xor-allow-ambiguous` the diagnostic
reports the alternate carry. Even and odd octal cuts of `2/3` have different
scaled limits, so the finite result cannot choose an infinite phase.

For a fixed-marker band use `--spatial-band-start` and
`--spatial-band-count`. For spatial start `s` and count `n`, the internally
checked octal exponents start at `-(s+n-1)` and the returned digits are in
the reverse order. The original integer width `w` stays fixed. Each
reflection sends exponent `k` to `w−1−k`. The first product starts at its
finite low edge. To determine the second incoming carry, the checker extends
a prefix of length K until both endpoints of [P/8^K, (P+1)/8^K] give the
same carry. If they still disagree at `--xor-tail-limit`, the request fails.
This route refuses integers and, for multiplier three, the exceptional
eventual octal cycle 52 or 25. The output covers only the requested band.

The producer and checker share the `--xor-max-cut-work` budget. The checker
recomputes the source prefix, first product, lower prefix, ordered digit
pairs, carry interval and output digits. The Isabelle issuer theorem checks
the mathematical witness model. The Python implementation and its resource
accounting have separate executable tests.

## Exact periodic rational continuation

`XorRealValue.next_rational()` requests an exact two-tick continuation for a
nonnegative, noninteger rational source. It bounds the source return to 128
digits and tracks the source remainder together with the first product carry.
The next fractional period is admitted only when its reversed second-carry
map has one fixed inlet and the existing finite witness checks the complete
prefix and period. The integer marker is obtained from the checked high-support
owner. Rational normalization handles a repeating all-seven tail and returns an
integer `Fraction` when the next source is integral; subsequent integer steps
belong to the dynamic-width owner. Ambiguous lower tails, including the
existing multiplier-three 52/25 cases, refuse. Work and state limits are
preflighted; ordinary band and high-support reads are unchanged.

`advance_rational(pairs)` composes these checked returns while the normalized
result retains the original octal marker width. Each pair receives a reserved
work share; exact whole-part divisions for marker transport are separately
charged. Integer endpoints are returned at the final pair and refused before
another fixed-marker action. Changed markers and unresolved carry returns
trigger refusal. For example, the multiplier-three return from `1/7` is
`52/7`, changing marker width from zero to one. On the next pair, the old
marker gives octal digits 7 and 1 at exponents 0 and 1, while the new marker
gives 5 and 2. Each result holds for every possible incoming carry.

If an exactly checked rational source returns to the retained anchor, the
action can skip complete cycles. It reserves each pair's work share and
charges the observed marker transport for every skipped cycle. It retains
one anchor and performs the final action.

## Checked source and native-query scope

For the fixed-marker two-tick oracle, `120+pi` has integer part 123 decimal,
which is 173 in octal. The checked octal prefixes are `425.551633…` for ×2
and `7247.400656…` for ×3. Equality of the two carries above the finite
integer part proves subsequent equality and zero output; equal residues alone
are used only with the checked common high digit. Isabelle's signed Machin
bounds and equal-endpoint quotient theorem connect the stated enclosure to an
exact floor. Their generic arithmetic lives in the shared
[arctangent bounds](../../proofs/isabelle/shared/arithmetic/real_source/Shared_Atan_Bounds.thy),
[scaled Machin enclosure](../../proofs/isabelle/shared/arithmetic/real_source/Shared_Machin_Scaled.thy),
[floor](../../proofs/isabelle/shared/arithmetic/real_source/Shared_Machin_Floor.thy), and
[loop-step](../../proofs/isabelle/shared/arithmetic/real_source/Shared_Atan_Loop.thy)
theories; the octal witness and source binding remain XOR-specific. Python's
acquisition loop, early break and budget accounting
remain separately tested executable behavior.

The explicit `NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY=1` route admits
bounded proper positive rational inputs for both ×2 and ×3, denominator at most
255. It uses one native query and three independent Python witness checks.
For ×3, a denominator divisible by 3 or a synchronization longer than the
admitted bound falls back. It is disabled by default. The compiled-source
capture binds the selected call to `std::bit_width`. The library implementation
and machine code remain outside that proof. See the
[weekly verification record](../sprints/week-of-2026-12-20/release-carry.md).

# Continued fractions of powers of five

Use this guide for digit windows, ordered products and finite safety.
For the ordinary continued fraction of a marked reversal cut, see
[finite reversal cuts](cli-reversal.md#finite-continued-fraction-of-the-padded-8-output).

[CLI reference](cli.md) · [Exit status](cli.md#exit-status) · [Budgets](cli.md#budgets-and-proof-scope)

- [Continued-fraction observations](#continued-fraction-observations)
- [Complete ordered rows](#complete-ordered-rows)
- [Weighted counts of decimal carry pairs](#weighted-counts-of-decimal-carry-pairs)
- [Polynomial observations of the decimal source](#polynomial-observations-of-the-decimal-source)
- [Projective disagreement](#projective-disagreement)
- [Finite safety cylinders](#finite-safety-cylinders)

## Continued-fraction observations

Read a window of decimal digits from a power of five and add one to each
digit. For example, reading both digits of `5^2 = 25` gives coefficients
3 and 6. The CLI combines those coefficients in order into a matrix
called a continuant.

The continued-fraction band takes the starting power-of-five exponent, the
decimal cut, the digit width, and the row count. The cut advances one place per
row. The packet contains the exact MSD-first continuant for the ordered rows.
An information-only band request can run independently of the Antihydra term.
The exponent may occupy up to 4,096 bits. The final cut uses at most 4,096
lift bits, and the band produces at most 4,096 coefficients. The source
checks that the final cut lies within the significant digits before folding.
Successive requests in one process can reuse an admitted wider diagonal
when the exponent-minus-cut offset, width, and final row agree. The
ordered product then changes by one boundary row. The wider cache
admission starts at exponent 64, nine rows, and 992 coefficients. The
optional native spatial-macro flag remains explicit.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --continued-fraction-band 1530,33,1,6
```

A fixed-cut temporal band instead reads the first `WIDTH` digits of the
zero-padded `CUT`-digit residue of each successive power of five. Its packet
contains the ordered continuant modulo 5 or 25. The source exponent must be at
least the cut, the cut is 4 through 18, and the row count may be zero or a
bounded 4,096-bit integer. The view skips complete identity spans and can
raise a single ordered physical-period product to cover multiple cycles.
The observer-work budget bounds opened digits, including all digits needed
for an ordered tail. Requests above that budget are unavailable.

Set `NUMBER_COMPILER_ENABLE_CF_TEMPORAL_LIFT=1` to try the half-period
shortcut for an admitted modulo-25 period at cuts 8 through 18. The shortcut
reads half the rows and derives the other half from the change in their
leading digits. It uses the same admission limits and returns the same matrix.

Set `NUMBER_COMPILER_ENABLE_CF_TEMPORAL_ROTOR=1` to also try a short
repeating band. The check uses the actual source phase to find how long the
repetition lasts. The receiver multiplies the matching rows in order, then
reads the remaining rows from the source. An unadmitted request uses the
existing physical receiver and observer limits.

The ordered CF API can also reuse a short single-row clip when it finds
the same digits in reverse order. Set
`NUMBER_COMPILER_ENABLE_CF_REVERSAL_CLIP=1` to try this within the
current source owner. Leading zeroes and clip width are preserved.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction \
  --continued-fraction-temporal-band 4,4,2,240 --modulus 5
```

An explicit `--continued-fraction-rotor R,Q,CUT,WIDTH,ROWS` proposes the
reference phase `R/Q` for an inner band of a fixed-cut temporal request. The
denominator must be coprime to 10, the inner band must lie inside the selected
physical band, and `ROWS` must equal the temporal row count. The source checks
the complete fractional drive at the two endpoints before using the phase.
The packet reports the signed terminal defect, matched-row count, exact ordered
prefix matrix, and first differing power-of-five exponent. The remaining rows
use the physical source. A mismatched drive reports the view as unavailable.

### Complete ordered rows

Use `--continued-fraction-complete-rows N` with modulus 5 or 25 to
multiply every unpadded row from 5 through 5^N. Each decimal digit
contributes its value plus one, in written order. Below 256 rows each digit
counts against `--max-observer-terms` (at most one million). For larger
products, each parent block supplies three successor digits. The reader
charges 2,366 setup slots, one lookup and one ordered join per interior
block, three digits on a miss, and the unpadded leading digits plus two
joins per row. `coefficient_count` still reports the total represented digits.
`terminal_dispatches` counts complete row requests to the digit source.
Zero complete-row requests can coexist with visits to every row and with
positive work on leading digits and missing blocks.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --modulus 5 --continued-fraction-complete-rows 256
```

The row-major entries are 3, 4, 1 and 0. A request with a covector
asks only for the transformation of that polynomial.

### Weighted counts of decimal carry pairs

Read the first two digits of a fixed-width decimal suffix of successive powers
of five, including leading zeros. Each digit sends a carry equal to half the
digit rounded down when multiplied by five. Use the more significant carry
first. For example, face 12 selects the pair (2, 2).

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --modulus 65537 \
  --continued-fraction-face-sums 1000,12,5,12
```

The arguments are starting exponent N, suffix width K, stride parameter S and
face number. Require 3 ≤ K ≤ 52, N ≥ K within 4096 bits and 2 ≤ S < K.
At position t the exponent is N + t × 2^(S−2). The query covers one period
of 2^(K−S) positions starting at zero. Face 5a+b selects carries (a,b).
Use 25 for all faces in numerical order. Each row of `moments` sums
binomial(t,j) over matching positions modulo 65537 for orders j from 0 to 6.
The first entry counts matches modulo 65537. This example gives
`[6,307,13168,54278,42414,43044,18200]`.

These sums describe two ports of the suffix. Ordered matrix products use the
separate band and row queries. The Python option is
`continued_fraction_face_sums=(1000,12,5,12)`. The portable implementation
scans bounded periods. Native builds can split the period or invert the
high coordinate. Requests exceeding the work or workspace limit fail explicitly.

### Polynomial observations of the decimal source

Use `--continued-fraction-covector=c0,...,cd` for the form
`sum(c_i X^i Y^(d-i))`. The receiver substitutes the ordered continuant
into the form and returns the coefficients in the same ascending order.
CLI degrees range from 0 to 8, each input coefficient has at most 128 bits,
and the modulus is a power of five from 5 through 390625.

For `--continued-fraction-temporal-band N,CUT,WIDTH,ROWS` with a form,
cuts range from 1 through 18 with `N >= CUT`. The ordered remainder acts
after the powered cycle. A form can return sooner than its matrix. The
reported cycle order belongs to that form alone. At most 4096 source
digits may be acquired, further limited by `--max-observer-terms`.

For `--continued-fraction-complete-rows ROWS`, each row contains all
significant digits, starting at the first power of five. This view checks
that both the form and its coordinate swap are fixed by the shear
`(X,Y) -> (X+Y,Y)`. Every partial quotient then swaps the two forms.
Only the parity of the total number of digits can affect the answer.
A form outside this class is rejected for a nonempty request.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --modulus 625 \
  --continued-fraction-temporal-band 2,2,2,100000001 \
  --continued-fraction-covector=-1,-6,2 --max-observer-terms 0

number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --modulus 5 \
  --continued-fraction-complete-rows 2 \
  --continued-fraction-covector=0,-1,0,0,0,1,0
```

Use `--continued-fraction-polynomial` for a real polynomial in ascending
powers of x of degree 1 through 8. The source defines the real number
`[0;6,3,6,2,3,6,...]`. Nonperiodicity excludes degrees one and two.
At higher degrees the receiver counts distinct real roots inside nested
open cylinders. It reports the first empty cylinder or `unresolved`
(exit 3) when a root survives. This search defaults to 4096 coefficients,
with an explicit limit from 1 through 100000. Survival proves no equality.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction \
  --continued-fraction-polynomial=-1,0,0,225 \
  --continued-fraction-max-coefficients 2
```

### Projective disagreement

To compare two ordered digit products, choose a starting point on the
six-point projective line modulo five. Count the inputs where the two
products send that point to different destinations.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction \
  --continued-fraction-exact-count 9,9,5,0,1,31,32,3
```

This gives 27 differing inputs. Use `--continued-fraction-defect` for
parity alone. The eight coordinates are the settled exponent, cut, width,
two ordered row offsets, free mask, fixed mask and sector (0–4 or 5 for
infinity). The exponent must reach the cut. Each input is `1 + 4u`,
where `u` combines the fixed bits with any subset of the disjoint free
bits below position `cut - 3`. Row offsets multiply this unit by the
corresponding power of five. The work limit is `--max-observer-terms`
up to one million. A parity of zero can include a positive even count.

### Finite safety cylinders

A finite continued-fraction cylinder uses `--safety-horizon` in physical
ticks, from 0 through 4,096. Its input concatenates the decimal digits of
`5^1, 5^2, ...` in most-significant-first order within each power and adds
one to each digit. The packet gives the shortest prefix that determines the
safe path, its ordered continuant, and exact rational bounds. Set
`--continued-fraction-max-coefficients` to bound the search. It accepts
1–100,000 and defaults to 20,000. An exhausted search reports `unknown`.
Use `--no-value` to request the independent cylinder without computing the
Antihydra term.

```sh
number-compiler antihydra --nth 0 --no-value --format json \
  --info arithmetic.continued-fraction --safety-horizon 96
```

For an opt-in retained reciprocal prefix, set
`NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR=1`. On macOS ARM64, the native
fractional guard is selected when the extension is available for horizons of
at least 1,024 and coefficient budgets of at least 128. Set either
`NUMBER_COMPILER_ENABLE_CF_DYADIC=0` or `NUMBER_COMPILER_ENABLE_CF_BATCH=0`
to select the portable guard. Setting both to `1` explicitly requests the
native guard. Both routes use the exact interval and coefficient budget, and
the portable guard handles a missing extension or optional capacity refusal.

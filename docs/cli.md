# CLI reference

Use `number-compiler FAMILY --nth N` to print a term. Add `--info NAME`
to ask for another result, such as a digit, a count of steps, or a proof
receipt. Use `--no-value` if you only need the information report.
[Console entry point](../src/number_compiler/api/cli.py) ·
[Typed Python queries](#typed-python-queries) · [Metrics reference](metrics.md)

## Find a family or capability

| Task | Start here |
| --- | --- |
| Reverse/add and explicit binary sources | [Reverse/add availability](#decimal-reverseadd-availability), [boundary certificates](#reverse-boundary-certificates) |
| Multiply/reverse and XOR | [2rev10 rational seeds](#exact-rational-2rev10-seeds), [5rev10 observations](#five-reversal-observations), [octal XOR](#octal-xor-reversal) |
| Collatz and Antihydra | [Collatz observations](#collatz-diagonal-carry-observations), [Antihydra observations](#antihydra-arithmetic-and-physical-observations) |
| Prime and power-number queries | [Pascal rows and reversal components](#pascal-rows-and-reversal-components), [prime rank/select limits](#prime-rankselect-resource-limits) |
| Comma terms and forks | [Comma queries](#comma-terms-and-forks) |
| Digits, matrices and continued fractions | [Output and observations](#output-and-observations), [reversal matrices](#reversal-matrices-and-traces), [continued fractions](#continued-fraction-observations) |
| Bounds, formats and Python | [Budgets and proof scope](#budgets-and-proof-scope), [exit status](#exit-status), [typed Python queries](#typed-python-queries) |

The family help and each option's guards remain authoritative for its supported
source, output and resource limits.

## Quick examples

Reverse/add flips the digits and adds the reversed number to the original.
For example, one decimal step from 120 gives `120 + 21 = 141`.
The `2rev10` and `5rev10` operations flip the digits first, then multiply
by 2 or 5. For base 6, use `2rev6` or `3rev6`. For base 14, use `2rev14`.
For example, `number-compiler 3rev6 --seed 1 --nth 2` prints 9 in decimal.
Each of these three commands steps through the requested index and refuses
requests beyond the step or state-bit budget.

Collatz divides an even number by 2 or multiplies an odd number
by 3 and adds 1. From 6, the first two Collatz steps give 3 and 10.

```sh
number-compiler --list-families
number-compiler reverse-add --seed 120 --nth 1
number-compiler collatz --seed 6 --nth 2
number-compiler antihydra --help
number-compiler reverse-add --seed 196 --nth 8
number-compiler reverse-add --seed 89 --first-palindrome-within 24 --format json
number-compiler 2rev10 --seed 10 --nth 1
number-compiler 5rev10 --seed 196 --nth 2
number-compiler collatz --nth 64 --seed 27
number-compiler antihydra --nth 64 --info safety.ledger --info temporal.clock
number-compiler fermat --nth 5 --info number-theory.primality --info number-theory.factor --format json
number-compiler mersenne --nth 131 --no-value --info number-theory.primality
number-compiler collatz --events 20 --seed 27 --info arithmetic.hensel
number-compiler collatz --events 20 --seed 27 --info safety.execution --format json
```

Use `number-compiler --list-families` to list the families. Family help
groups term selection, presentation, resource limits, and
observation controls. The observation groups reflect the registered scope of
each control. Shared controls appear once, even when several views consume them.

## Pascal rows and reversal components

Starting from 1, Rule 60 takes the XOR of the current row with its one-bit
left shift. Translated Rule 90 shifts by two bits. Row 3 gives 15 and 85,
respectively. A primality request can identify a proper Fermat factor from
the row index alone. A single selected factor beyond the checking budget
gives an unknown result.

```sh
number-compiler rule60 --nth 3
number-compiler rule90 --nth 3 --no-value --info number-theory.primality --format json
number-compiler collatz --seed 6 --nth 0 --no-value --info temporal.scc --format json
number-compiler reverse-add --seed 196 --nth 0 --no-value --info temporal.scc --format json
number-compiler 2rev10 --seed 17781568 --nth 0 --no-value --info temporal.scc --format json
number-compiler 5rev10 --seed 2580003 --nth 0 --no-value --info temporal.scc --format json
```

The SCC report shows strongly connected components and exits in a bounded
candidate graph. The double-reverse graph tracks both borders. Five-reverse
uses a three-digit prefix and conditional inlet choices. The separate
`source_guard` describes the literal seed at tick zero. A cyclic component
alone cannot authorize skipping physical steps.

Collatz and decimal reverse/add accept this observation at `--nth 0` for
seeds up to 4,096 bits. Collatz reports the two lift-bit successors of
each CRT selector state. A guarded open path can start in a cyclic component.
The first edge uses the accelerated step, so an odd seed takes two physical ticks.
Reverse/add reports the post-step Q19 core. Each edge lists the target ID,
incoming high carry (`null` admits both) and width growth. An initial border
outside the core has no initial ID. A nonempty middle supplies the first carry.

## Exact rational `2rev10` seeds

Choose an even physical tick for a fractional seed. These examples
return `1/5` and `37/65` respectively.

```sh
number-compiler 2rev10 --seed 0.5 --nth 2
number-compiler 2rev10 --seed 1/7 --nth 2
```

A terminating seed `m/10^s` keeps its shortest initial decimal scale.
The integer evaluator evolves `m` and divides the result by `10^s`.
For a repeating seed each pair applies rightward decimal carry and then
ordinary doubling. Both paths return exact reduced fractions.
The Python equivalent is
`NumberCompiler().nth_rational_double_reverse(Fraction(1, 7), 2)`.

The repeating route constructs a bounded decimal carry prefix and
period for each pair of ticks. This bounded evaluation leaves future equivalence and fixed-cut
periodicity open.
Integer seeds continue to use the existing integer route and defaults.

For `2rev10`, `5rev10`, `2rev6`, `3rev6` and `2rev14`, pass both spatial
bounds to read the exact fractional endpoint in the family's radix. Roots
that reduce to noninteger fractions follow this same route. For example,

```sh
number-compiler 2rev10 --seed 1/7 --nth 2 --spatial-band-start 0 --spatial-band-count 7 --format json
```

The endpoint is `37/65`. The band begins at the units digit and reads
`[0, 5, 6, 9, 2, 3, 0]`. Ordinarily the evaluator computes the exact endpoint
first, then advances its remainder to the requested fractional place.
Terminating expansions use trailing zeros. Integer inputs retain their
units-first integer observations.

For `reverse-add`, the same bounds read an exact rational or perfect-root
endpoint in the iteration radix selected by `--base`. Each tick uses the
canonical reverse-add expansion. For example, after two ticks `8/7` reaches
`1224/91` in decimal. Its tens through fourth fractional digits are
`[1, 3, 4, 5, 0, 5]`.

```sh
number-compiler reverse-add --seed 8/7 --nth 2 --spatial-band-start -1 --spatial-band-count 6 --format json
```

In base 2, integer reverse/add can jump over four-tick returns after
checking all four additions on runs whose lengths depend on a common
parameter. Discovery for short seeds charges up to 640 physical steps
when the certificate fits, with the original 64-step search otherwise.
Failure to certify a return keeps the ordinary executor.
The experimental setting `NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH=1`
also checks unequal run lengths. It tries up to 64 source positions and
checks at most 16 states per cycle. Earlier entry can cost more than
the default search. If the extra guard fails, the default check still runs.

For periodic binary rationals at 128 ticks or more, the exact endpoint can use a
contracting cycle when the residue, width phase and every carry guard
close. Fractional-only bands use the same guard and compute the residue
without constructing the whole part. Both paths retain the endpoint size cap.

```sh
number-compiler reverse-add --base 2 --seed 16 --nth 1000 --output-base 2
number-compiler reverse-add --base 2 --seed 56/55 --nth 256 --format json
```

For a repeating rational, `--backward-source inverse_residue` explicitly
selects the usual periodic reversal. It requires a nonterminating period.
Omitting the option keeps both terminating and repeating rational behavior.

For binary sources strictly between 1 and 2, choose a [marked approximation
law](research/reverse-add.md#two-exact-binary-approximation-phases) to read
an exact rational, quadratic square root or `phi`. The JSON band gives the
original source, law, tick and coefficients of the exact value `(a*x+b)/d`.
An omitted `denominator` means that `d=1`.
Position zero is the units bit. The default band runs from −2 through 16.

| Backward source | Tick 0 | Tick 1 | Tick 2 | Tick 3 |
| --- | --- | --- | --- | --- |
| `complement_reflected` | x | 4−x | 3x | unavailable |
| `zero_padded` | x | x | 2x−1 | (5x−3)/2 below 3/2, otherwise 3x |

At exactly 3/2 the terminating binary prefix selects the upper branch.
The marked third tick gives 9/2. Ordinary finite reverse-add gives 9.

```sh
number-compiler reverse-add --base 2 --seed 'sqrt(2)' --backward-source complement_reflected --nth 1 --format json
number-compiler reverse-add --base 2 --seed phi --backward-source zero_padded --nth 2 --spatial-band-start 80 --spatial-band-count 12 --format json
```

These laws track the original marked source even when tick one reads back
the same value. Later ticks are unsupported. An explicit law on a rational
selects its binary approximation limits, which can differ from ordinary reversal.

Set `NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE=1` to try the
compiled binary reader for small source components and bands ending at
fractional position 32 or earlier. The host checks the returned floor and
digits against the exact source. Other requests use the ordinary exact reader.

The optional native backward source is enabled with
`NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX=1`. For an admitted reduced
proper repeating fraction, it can supply the backward period for a
reverse-add endpoint. A one-tick fractional `reverse-add` band beginning at
coordinate 1 or later can also use it to read selected digits directly.
For two ticks, a checked band can supply both carry directions when the
first sum stays below one and the surrounding columns resolve both carries.
Otherwise the evaluator computes the first endpoint before selecting the
second band.
If the first result terminates, the existing finite-marker rules apply.
A reduced denominator dividing `b - 1` gives a repeated digit `d`.
When `2*d < b - 1` and the state budget suffices, one checked source digit
determines the second fractional band without a period scan.

The general selected route requires base 2–36, a denominator at most `2^31-1`
coprime to the base, a bounded start and at most 4,096 source digits including
carry lookahead. The conservative complete-endpoint bit bound must also fit
`--max-state-bits`. A neutral lookahead resolves to the canonical carry only
after checking either `q - 1` columns or a positive length `L` with
`b^L mod q = 1`.
If the carry remains unresolved or native support is missing, the evaluator
uses the exact endpoint path. All normal step, state and output limits still apply.
The guarantee covers the selected window only.

Odd ticks and integer-orbit observers are not available on fractional multiply/reverse seeds.
This endpoint is capped by `--max-steps`, `--max-state-bits`, and
`--max-output-bits`. Refusals publish no partial value.

Use `sqrt(P/Q)` to read a bounded window of an irrational square root.

```sh
number-compiler 2rev10 --seed 'sqrt(2)' --nth 2 --info spatial.digit-band --spatial-band-start 0 --spatial-band-count 16 --format json
```

It gives the digits `5656852071294162`, with units at coordinate 0 and
tenths at 1. Unlike integer digit bands, coordinates increase to the right
of the radix point and can be negative. This query gives no temporal period
claim. The corresponding API is `NumberCompiler().sqrt_double_reverse_band(Fraction(2), 2, 0, 16)`.

The same `--spatial-band-start` and `--spatial-band-count` pair selects real-source windows for `5rev10`, `2rev6`, `3rev6`, and `2rev14`. For explicit windows, supply both bounds. Noninteger `xor2rev8` and `xor3rev8` also accept the spatial pair for a two-tick JSON band, in radix-relative left-to-right order. For XOR, a spatial window `(s, n)` corresponds to octal exponents starting at `-(s+n-1)` in increasing order, and the returned digits reverse that exponent order. A finite XOR band does not by itself certify a full real scalar or finite high support.

All seven families accept `phi` (also `(1+sqrt(5))/2`), `e`, `pi` and
nonnegative integer offsets such as `120+e` and `120+pi`. Quote expressions
containing parentheses in a shell. For example, this reads the units digit
and eight fractional base-six digits after two steps.

```sh
number-compiler 3rev6 --seed phi --nth 2 --spatial-band-start 0 --spatial-band-count 9 --format json
```

The source checks integer square-root bounds or a rational series enclosure
before issuing digits. An unresolved carry or exhausted budget stops the query.
Reverse-add supports exact rational seeds and roots that simplify to rationals.

## Finite continued fraction of the padded √8 output

The ordinary continued fraction of the two-step `2rev10` output from `sqrt(8)` can be read from a bounded exact source interval.

```sh
number-compiler 2rev10 --seed 'sqrt(8)' --nth 2 --no-value --info arithmetic.continued-fraction --continued-fraction-source-digits 9 --continued-fraction-coefficients 9 --format json
```

The source digit and requested coefficient budgets are charged before source acquisition. `--continued-fraction-max-source-digits` and `--continued-fraction-max-coefficients` bound those demands. `--max-state-bits` also limits the source calculation. When the interval crosses an integer boundary, the observation returns the certified partial prefix with `complete: false` and exits 3. This finite readout makes no claim about eventual periodicity.

The following query uses an explicitly marked finite rational cut.

```sh
number-compiler 2rev10 --seed 1/7 --nth 2 --no-value --info arithmetic.continued-fraction --continued-fraction-physical-cut 12 --continued-fraction-source-digits 12 --continued-fraction-coefficients 1 --continued-fraction-max-work 1000000000 --format json
```

This query reports a two-step physical cut and its phase limit, identified by
the `topology` value `finite_radix_cut_phase`; it is not the canonical unmarked rational
term. The same physical-cut options are available for `5rev10`, `2rev6`, `3rev6`,
and `2rev14`, using each family's radix and multiplier. The source must be a
nonnegative, nonintegral rational with denominator coprime to that radix and
a period that returns within the cut. The source digit
count must equal the cut so the full acquisition is charged. The cut and work
limit must both be explicit. The source-digit, coefficient and state limits
also apply. `first_side` records whether the first physical cut approaches
its phase limit from below, above, or exactly. An unresolved marker, width or
CF boundary stops the query rather than selecting a different topology.

For a finite cut in another coprime geometry, use the single shared entry:

```sh
number-compiler coprime-reverse-cut --seed 1/7 --radix 10 --multiplier 3 --nth 2 --no-value --info arithmetic.continued-fraction --continued-fraction-physical-cut 12 --continued-fraction-source-digits 12 --continued-fraction-coefficients 1 --continued-fraction-max-work 1000000000 --format json
```

This entry admits `2 <= multiplier < radix <= 16` with coprime multiplier
and radix. The same pure-period, width, source and work guards apply; the output
records the radix, multiplier and authenticated endpoint side. It supplies only
this finite two-tick physical observation, not arbitrary terms or an infinite
reversal orbit. Unsupported or unresolved sources are refused.

A nonsquare positive integer root, such as `--seed 'sqrt(2)'`, is also
accepted for an explicit finite cut. Its radix digits are certified before
reversal, and the source and first-result markers are fixed for that cut. The
`finite_quadratic_radix_cut` packet identifies this exact finite operation;
it does not infer an infinite backward stream or an irrational reversal limit.

## Exact nth-root `2rev10` seeds

Use `root(degree,radicand)` with an exact nonnegative integer or fraction.
Degrees range from 1 to 64. An irrational root supports the same even-tick
`spatial.digit-band` query as `sqrt(2)`. A perfect rational root uses the
rational value route, so `--seed 'root(3,1/8)' --nth 2` returns `1/5`.
The API offers `root_double_reverse_band` for irrational roots and
`nth_root_double_reverse` for rational perfect roots. Precision and work
limits can refuse a request. No period claim follows from a digit window.

## `2rev10` help groups

The registered controls below accompany the selectors and `--info` on the
`2rev10 --help` page.

<!-- cli-2rev10-groups:start -->
| Help group | Registered controls |
| --- | --- |
| Term selection | `--seed` |
| Output and presentation | `--format`, `--output-base`, `--no-value` |
| Resource limits | `--max-output-bits`, `--max-index-bits`, `--max-steps`, `--max-state-bits` |
| Observation options | `--spatial-pair-bank-position`, `--spatial-bank-morphism-count`, `--temporal-grammar-period`, `--arithmetic-radix-places` |
| Arithmetic observation options | `--arithmetic-modular-kind`, `--hasse-mask`, `--cartier-forbidden`, `--hasse-channel`, `--arithmetic-dyadic-bits`, `--continued-fraction-max-coefficients`, `--continued-fraction-source-digits`, `--continued-fraction-coefficients`, `--continued-fraction-max-source-digits`, `--continued-fraction-physical-cut`, `--continued-fraction-max-work` |
| Temporal observation options | `--temporal-clock-detail`, `--temporal-accumulator-kind`, `--temporal-closed-form-kind`, `--temporal-matrix-kind`, `--temporal-matrix-steps`, `--temporal-matrix-pair-depth`, `--temporal-matrix-band-width`, `--temporal-matrix-coefficients`, `--temporal-matrix-modulus`, `--temporal-prefix-horizon`, `--temporal-period-samples`, `--temporal-defect-digits`, `--temporal-period-stride`, `--temporal-period-depth`, `--temporal-period-max-lag`, `--temporal-period-drivers`, `--temporal-closed-form-modulus`, `--temporal-open-ring-lookback`, `--temporal-grammar-position`, `--temporal-walsh-start` |
| Spatial observation options | `--spatial-stencil-position`, `--spatial-band-start`, `--spatial-band-count` |
<!-- cli-2rev10-groups:end -->

## Shared observation work

| Requests | Shared work and output |
| --- | --- |
| Reverse/add default `temporal.accumulator` and explicit `--temporal-accumulator-kind alternating` | Both select the same registered accumulator view. |
| Reverse/add alternating accumulator and mod-99 innovation matrix | Both use the same powered mod-99 source action. The matrix needs the source reversal residue. Each request keeps its own packet. |
| Antihydra `spatial.tape` and `arithmetic.twisted` | Both request the same signed tape with the same controls. A joint query shares the tape and publishes both observation names. |
| `temporal.matrix` and `temporal.matrix.trace` | A joint query shares the admitted matrix action. The trace packet carries the explicitly demanded chronological detail. |
| Reverse/add `temporal.stencil` and `2rev10` `spatial.stencil` | The former observes chronological carry and borrow structure. The latter selects an LSD-indexed spatial position under the reflected source law. |

## Indices and parameters

The CLI checks index syntax and bit limits before sizing a marked digit
window. Noninteger multiply/reverse requests need an even tick, and the
anchored XOR real route needs tick two. An exact integer root such as
`sqrt(4)` follows the integer clock. Reverse/add retains odd rational ticks.

For value requests the registry checks mandatory source limits and proven
lower bounds on output size before constructing an evaluator. Execution
still enforces intermediate and final limits. A fallback step limit applies
only when the corresponding fallback runs.

`--nth-power10 K` selects the exact index `10^K` for an integer `K ≥ 0`.
`K=0` selects index 1. It is mutually exclusive with `--nth`, `--events`,
and `--first-palindrome-within`. `--max-index-bits` defaults to 1,000,000 and bounds
both explicit and power-of-ten indices before construction; invalid inputs or
exhausted budgets exit 2. No expression or floating-point parser is involved.
These selectors retain each family's index unit and do not imply cheap
execution at that horizon.

```sh
number-compiler collatz --seed 27 --nth-power10 6
number-compiler comma --nth-power10 8 --info metrics --format json
number-compiler fermat --nth-power10 3 --no-value --info metrics --format json
```

### First palindrome search

A palindrome reads the same forwards and backwards, such as 141. For
decimal `reverse-add` and `2rev10`, `--first-palindrome-within N` searches
physical generations 1 through N, inclusively. The seed is generation zero.
A successful value is the earliest generation, or `none` if the entire interval
has been excluded. JSON reports `first_generation` and `searched_through`
under `info["first-palindrome-within"]`. At horizon zero these are `null` and
`0`. Reverse/add can certify a bounded prefix of up to 4,096 physical steps per search.
An earlier hit answers a longer request. When a longer interval remains open,
JSON reports the last covered generation in the unresolved result. Double
reverse uses its source and step budgets. A budget refusal has a nonzero exit
status.

### Power-of-ten index display

Compact queries present the coordinate as
`{"index": {"encoding": "power10", "exponent": 6}}` in JSON and information
packets. Diagnostics keep the coordinate compact; symbolic output uses `10^K`.
Ordinary `--nth` presentation is unchanged. Execution still receives an exact
binary integer. For example, `--nth-power10 6 --max-index-bits 19` refuses
before sequence construction: one million requires 20 bits.


### Family index units

Reverse/add, double-reversal, five-reversal and Collatz count iterations from the supplied
source at index zero. Antihydra's arithmetic return index starts at 0 with
value 8. [Antihydra arithmetic and physical observations](#antihydra-arithmetic-and-physical-observations)
Named prime queries use zero-based positions at or above `--start`. Fermat uses
its zero-based sequence index, and `mersenne` uses a positive exponent. The
[OEIS commands](#oeis-commands) use their own published coordinates.

## Five-reversal observations

One `5rev10` step turns 120 into 21 and then multiplies by 5 to give 105.
The seed is the term at index zero. Exact bounded execution defaults to
4,096 physical steps and 4,096 state bits and checks the actual width
after decimal zero trimming.

`arithmetic.modular` projects the all-source mod-45 clock without constructing
the full term; its modulus must divide 45. A finite source certificate does not
authorize repeating a border cycle beyond that certificate's horizon.
[Full endpoint and guarded readouts](research/rev10.md#source-issued-digit-bands)

`5rev10 --info arithmetic.modular --arithmetic-modular-kind digit-field` reports the variable-width concatenation
of the blocks `decimal(5*d)` modulo \(9\cdot5^k\).
`--arithmetic-modular-places k` defaults to 2, which uses the universal
mod-225 action without constructing a physical term. Higher precision reads
a bounded physical suffix. `temporal.closed-form` reports the unnormalized
reflected H action at `--temporal-closed-form-places` decimal places.
`--temporal-closed-form-digits` separately requests exact normalized low digits
and their carry masks, subject to the source and moving-cut budgets.

```sh
number-compiler 5rev10 --seed 196 --nth-power10 60 --no-value --info arithmetic.modular --arithmetic-modular-kind digit-field --format json
number-compiler 5rev10 --seed 196 --nth 209 --no-value --info temporal.closed-form --temporal-closed-form-digits 4 --format json
```

Use `spatial.digit-band` with `2rev10` or `5rev10` to read ordinary decimal
digits at any admitted coordinate. Coordinates start at the units digit and the result reads
toward the leading digit. The output allowance charges four bits per
digit. Requests that fall outside a source-action guard use exact
bounded evaluation.

```sh
number-compiler 5rev10 --seed 10 --nth 3 --no-value --info spatial.digit-band --spatial-band-start 0 --spatial-band-count 4 --format json
```

The example returns `0620`, which includes the units zero and one zero
beyond the end of the term.

## Selected reversal width and weights

To count how many digits a number gained or lost, first choose which
steps to include. For example, `5rev10` sends 1000 to 5 and then to 25.
The first step loses three digits and the second gains one. For
`2rev10`, `5rev10`, and decimal `reverse-add`,
`--info arithmetic.hasse` selects physical transitions before the requested
index. `--hasse-mask` sets required binary tick bits and `--cartier-forbidden`
sets bits that must be zero. Both default to zero, which selects every tick.
The masks must be disjoint. The `width`, `birth`, and `shrink` channels sum
net width change, positive change, or the size of negative change modulo nine.
The `harmonic` channel returns a weighted Hermite coefficient in
`GF(2)[z]/(z^6+z^3+1)`.

```sh
number-compiler 2rev10 --seed 196 --nth 4096 --no-value --info arithmetic.hasse --hasse-channel birth --hasse-mask 5 --cartier-forbidden 16 --format json
number-compiler 5rev10 --seed 1000 --nth 2 --no-value --info arithmetic.hasse --format json
```

Use `--no-value` to ask only for the observation. When the source cannot
determine the selected change within its guard, the packet reports
`unavailable` and an observation-only request exits with status 3.
The same demand is available through `NumberCompiler.project_reversal_phase`.
Physical startup steps and examined source digits describe the entry work.
The decimal reverse/add response reports any ordered source-port layers or
U/V guard nodes separately.
[Source scope and coefficient definitions](research/rev10.md#selected-physical-width-and-weighted-coefficients)

For `5rev10`, the experimental setting
`NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT=1` enables a finite
`--info arithmetic.hasse --hasse-channel width --no-value` route for
complete pairs. Channels `birth` and `shrink` sum the positive and negative
width changes separately at each physical tick, so growth and shrinkage
within a pair do not cancel. The check needs 12 extra ticks of `--max-steps` for the source
check. The initial and emitted high digits must agree over the requested
horizon and the low wake must have enough clearance. The result refers to
the original seed. The check grants no authority beyond that horizon.

With the repeat option enabled, `NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR=1`
also tries a periodic high prefix. It checks the source through the additional
12-digit halo and compares the ordered high stream after six pairs. If the
check misses, the ordinary cone comparison can use the remaining budget.

## Reversal matrices and traces

A matrix can summarize how a block of steps changes a set of inputs.
The order matters because the later steps act on the earlier results.
The reversal families use `temporal.matrix` for demanded ordered outputs as
well as source transfer. `--temporal-matrix-kind digit-band` uses
`--temporal-matrix-band-width` in decimal digits (default 2).
The horizon `--temporal-matrix-steps` always counts physical ticks. `2rev10`
digit-band requests require multiples of four; reverse/add retains its
128-tick limit. Source certificates can impose tighter limits than the public
4,096-tick ceiling.
`temporal.matrix.trace` requests bounded chronological detail, at most 128
ticks. Ordered outputs use `--temporal-matrix-modulus` (default 1,000,000,007)
and optional `--temporal-matrix-coefficients=1,-2,3` for a degree-zero through
degree-eight covector. Coefficients are ordered by the power of the first
coordinate. Later chronological column actions multiply on the left. These
are finite mathematical observations, not selectable execution algorithms or
certificates of unrestricted future closure. Reverse/add's existing innovation
kind retains its own default modulus behavior. Bit-fibre `carry-continuant`
outputs are not advertised until their concrete source-period refinement is
accepted. A base-five port is not a bit-fibre certificate.

## Double-reversal observations

One `2rev10` step rewrites 10 as 1 and doubles it to give 2.
`--max-steps` and `--max-state-bits` both default to 4,096. The family supports
output formats, output bases, the bounded `--first-palindrome-within`
selector and the observations in its generated capability table.

The demanded `temporal.closed-form` packet reports source-bound carry and moment
ports from the completed endpoint. `--temporal-closed-form-modulus M` projects
them modulo a positive integer without authorizing an approximate branch or
phase decision. The packet retains original-source fields and separately
reports an admitted transient prefix and affine suffix. Its suffix shift is
derived from the endpoint and supplies no new predictive source certificate.
Metrics alone never construct these ports.

`--info spatial.stencil --spatial-stencil-position P` demands one LSD-indexed
digit from an admitted temporal cylinder. A single stencil request with
`--no-value` can use a source-certified C0 aperture beyond the full-term step
limit. The finite prefix, clipped recurrence, and packed state must still fit
their budgets. This route returns the selected digit.
For seed 1, the packed suffix aperture admits tick 9967 at the default limits.
The CLI reports digit 6 at position 414 and a physical width of 4983.
Within one compiler owner, the checked suffix returns every 576 ticks with
288 more digits of width. This receipt covers the low 417 digits at those
return ticks. An earlier source at tick 2623 covers the low 114 digits at
its own 576-tick intervals.

For seed 1 and any odd tick from 9967, a no-value digit band can also
read within the first 415 leading digits or the last 417 trailing digits.
The entire band must fit one end. Indices always count from the units
digit. At tick 9967, start 4568 and count 2 give `12` in units-first
order. At tick 10543 the corresponding start is 4856 and the digits
are `54`. The [two return periods](research/rev10.md#two-returns-at-cut-415)
explain why the leading digits can change while the suffix stays fixed.

For example, the second command below reads three consecutive digits
from the units end in increasing index order. It returns `867` at tick
11695, as it does at tick 9967.

```bash
number-compiler 2rev10 --seed 1 --nth 9967 --no-value --info spatial.stencil --spatial-stencil-position 414 --format json
number-compiler 2rev10 --seed 1 --nth 11695 --no-value --info spatial.digit-band --spatial-band-start 413 --spatial-band-count 3 --format json
```

`--info temporal.bank` reports the
admitted border’s forced growth/carry word and separately labeled bounds for
conditional observers. Both share bounded, charged entry discovery and avoid
rendering the full endpoint. A source without a certified entry returns an
unavailable observation with exit 3. `spatial.pair-bank` uses a final
outer-to-inner pair coordinate. `temporal.grammar` uses an entry-source
coordinate and a supplied `--temporal-grammar-period`. Periods 1–8 support
bounded orbit discovery. Periods 9–128 require an exact one-pair rotation
on both source-certified halos. This route reports the two oriented words,
their entry offsets and shifts, and keeps the moving reflected cut in its
physical phase. Their coordinate units are explicit
in JSON.

`temporal.carry-safety` on `2rev10` reports the source-derived three-cell
carry constraints and conditional component bounds. It does not construct the
full border graph or authorize repeating an entire source from a compatible
border trace. The source width change includes trailing-zero contraction.
Summary and metrics requests do not demand this analysis.

For `2rev10`, `arithmetic.radix25-shift` projects the original decimal
source through its exact radix-2/5 shift and carry correction.
`temporal.radix-walsh` demands a source-certified finite temporal bank and its
64-lane Walsh/F5 projection. Use `--arithmetic-radix-places`,
`--temporal-walsh-start`, and the shared `--temporal-grammar-position` and
`--temporal-grammar-period` options. Conditional borrow-ingress responses are
not a global innovation tape. The ordinary value route does not demand these
spectral projections.

```sh
number-compiler 2rev10 --seed 196 --nth 0 --no-value --info arithmetic.radix25-shift --arithmetic-radix-places 8 --format json
```

## Grouped result views

Use each view flag more than once to request several results under one
information category. Unsupported combinations fail at parsing. JSON puts
each selected view under `info[category]["views"][view]`, with its law, clock
unit, coordinate, authority scope, status, and value. Compatible views share
one source preparation. Each value retains its own precision and coverage.

<!-- cli-views:start -->
| Category | View flag | Views |
| --- | --- | --- |
| `arithmetic.modular` | `--arithmetic-modular-kind` | `dyadic` (reverse-add, 2rev10, 5rev10), `endpoint` (reverse-add, 5rev10, collatz, antihydra), `residue` (reverse-add, 2rev10), `mixed-adic` (2rev10), `digit-field` (5rev10) |
| `temporal.clock` | `--temporal-clock-detail` | `residue-period` (2rev10), `defect-samples` (2rev10) |
| `temporal.accumulator` | `--temporal-accumulator-kind` | `alternating` (reverse-add, 2rev10, collatz), `single` (collatz) |
| `temporal.closed-form` | `--temporal-closed-form-kind` | `source-action` (reverse-add, 2rev10), `endpoint` (2rev10, 5rev10) |
| `safety.ledger` | `--safety-ledger-detail` | `finite-guard` (antihydra), `finite-safety` (antihydra) |
| `temporal.macro` | `--temporal-macro-kind` | `executed` (collatz), `graph-action` (antihydra), `graph-path` (antihydra) |
<!-- cli-views:end -->

### Factored Fermat and Mersenne candidates

For a supported candidate, the compiler can multiply in a small polynomial
quotient and check whether a coefficient shares a proper divisor with the
candidate. For example, `mersenne --nth 47 --info number-theory.factor`
finds `2351` and reports its exact cofactor. The packet identifies the
polynomial and counts the modular coefficient products used to obtain the
result. A quotient that finds no divisor leaves any other decision method
in control. [Proper-factor theorem and quotient laws](../proofs/isabelle/integration/etale/factored_quotient/Special_Factored_Quotient.thy)

To inspect the raw binary word behind an issued factor recipe, add
`--factor-quotient-band START,COUNT` with the factor observation. The start
counts from the least significant bit and the count is at most 64. Use
`COMPONENT,START,COUNT` to select a zero-based component of a sum or
difference. The band reports the physical predecessor word and identifies the
sign and reflection used separately by the coefficient action.
Supply up to four `START,COUNT` pairs in one flag to read ordered bands from
the same checked source. An optional component precedes all the pairs. The
combined count is charged against the output limit, and the JSON response
places multiple results in `quotient_bands` in request order.

```sh
number-compiler mersenne --nth 223 --no-value --info number-theory.factor \
  --factor-quotient-band 112,32 --format json
number-compiler mersenne --nth 223 --no-value --info number-theory.factor \
  --factor-quotient-band 96,32,128,16,111,32 --format json
```

On macOS ARM64, a native wheel uses the bounded word-RAM leaf for an unresolved
seam. Set `NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT=0` to use the Python
receiver. Other platforms can build the leaf with
`NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT=1` and enable it with
`NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT=1`. Reused whole tiles and
factor-only requests need no native dispatch.

### Antihydra finite safety and ledger

Ask the ledger view for the balance, its lowest point, and the first
negative return in the requested prefix. The finite safety view checks
the fractional part of a supplied real tail over that prefix.
The finite safety and graph views use the same fractional tail and count
physical ticks. The graph view covers the certified 60/40 row and its
rotation, up to 2,048 copies.
[How finite checks relate to the conditional halt theorem](research/antihydra-mahler.md#a-conditional-result-for-z-safe-orbits)

Set `NUMBER_COMPILER_ENABLE_MAHLER_DIGIT_REFUSAL=1` to try the bounded
digit check for a refusal on the first or second tick. An admitted first
tick still uses the exact source action.

For example, at index 2 the centered integer is 17. With a supplied
fraction of `53/108`, a two-tick finite safety request reaches integer 39
and fraction `17/48`. The integer source and the fraction independently
select the two-tick return. The verifier checks the intermediate cuts and
the receiving odd guard. The result describes only the supplied finite
tail. [Checked odd-return equations](../proofs/isabelle/integration/antihydra_mahler/return_algebra/Mahler_Odd_Return_Algebra.thy)

```sh
number-compiler antihydra --nth 254 --no-value --format json \
  --info safety.ledger --safety-ledger-detail finite-safety --safety-horizon 4 \
  --info temporal.macro --temporal-macro-kind graph-action --temporal-macro-copies 2 \
  --fractional-tail 1/57
```

The explicit `graph-path` kind reports the selected decimal edge and a
finite safety result for the same fractional source. An admitted one-copy
request uses the ordered two-tick action. Longer or unadmitted requests use
the existing finite safety evaluator. The reported edge describes the first
physical tick and grants finite-path authority.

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

## Reversal residue and carry views

A residue is the remainder after division. For example, 123 modulo 99
is 24. Reverse/add and `2rev10` support `--info arithmetic.modular --arithmetic-modular-kind residue`
without rendering an endpoint. Reverse/add predicts modulo 99. The certified 2rev10
width clock predicts modulo 99 and 198. These scalar projections do not select
future carry banks or authorize a full digit word.

Reverse/add's `temporal.accumulator` with the `alternating` view reports both
accumulator residues with their physical phase. Innovation matrices requested
with `--temporal-matrix-modulus 99` use this same bounded-bootstrap, powered
projection without constructing a Q19 endpoint. This projection admits source
seeds of at most 4,096 decimal digits and charges its source scan and arithmetic
under the query ledger; the requested generation is powered logarithmically.
Other moduli retain their
existing source requirements. Collatz's `temporal.accumulator` with `--temporal-accumulator-kind alternating` reports
the exact added and subtracted physical-operation totals, including a pending
odd half-step, from the admitted joint action.

`reverse-add --info temporal.closed-form --temporal-closed-form-kind source-action` reads the completed scheduler endpoint
and its correlated center/carry ports for indices 2 through 4097. Width and
digit consumers share that occurrence; this observation does not replay the
trajectory. Its measured Q19 block count does not imply logarithmic temporal
construction. `2rev10 --info temporal.closed-form --temporal-closed-form-kind source-action` publishes the exact source
entry and powered endpoint. Optional `--temporal-period-samples` requests a
bounded center-window scan, controlled by `--temporal-period-stride`,
`--temporal-period-depth` and `--temporal-period-max-lag`. The default sample
count is zero. Finite matching windows never certify an infinite period.

`reverse-add --info temporal.mirrored-diagonal` requests a finite decimal
center-carry action. Requests through 512 physical ticks keep the fixed horizon.
Longer intervals require a seed of at most 256 bits and are capped at 331,264
width-weighted work units, 10,000 scratch nodes, and any stricter request scratch
budget. Admission is checked before each tick and can refuse shorter intervals.
Its `center11` packet includes
the two half-word residues and their accumulated difference, which differs from
the difference at just the final endpoint. The action retains exact source and
carry seams. This diagnostic evaluates the bounded seed trajectory, rather than
reusing a completed successor path. It supplies no autonomous future-port program; ordinary output,
metrics and temporal summaries do not construct this diagnostic.

For `2rev10`, `temporal.clock` with `--temporal-clock-detail defect-samples` requests finite carry-defect samples
from a shared causal halo. `--temporal-defect-digits` selects up to 96 low
decimal positions, with 8 used when omitted for this observation.
`--temporal-period-samples` selects at most 128 four-generation samples;
the defect observation uses 24 when no positive count is supplied.
Stride and maximum lag use the existing temporal-period options. Supplying
positive defect digits and samples with the `source-action` closed-form view requests
the same finite samples and checks their suffix against its exact endpoint.
Combined requests reuse that checked result. Candidate periods remain finite
observations, not authority to repeat a physical source action indefinitely.

For `2rev10`, `temporal.accumulator` reports the source-guarded Laurent
accumulator modulo 198 and its first decimal jet modulo 1980. A separate
`temporal.clock` request with `--temporal-clock-detail residue-period` reports
the exact mod-99 and mod-198 lassos. Both can consume the action issued for
`arithmetic.modular` at the same source and generation.

`2rev10 --info arithmetic.modular --arithmetic-modular-kind mixed-adic` admits a bounded source prefix into the
closed outer border and powers its phase, width parity and residue modulo 99.
It returns the exact residue modulo 1980, the four oriented digit fields and
a set of possible residues modulo 9900. The latter is an enclosure.
The mod-18/90 field returns after 72 and 576 ticks on that border. The
mixed state can have a different period. A source outside the admitted border
returns an unavailable observation.

```sh
number-compiler reverse-add --seed 196 --nth 64 --no-value --info temporal.closed-form --temporal-closed-form-kind source-action --format json
number-compiler 2rev10 --seed 196 --nth 128 --no-value --info temporal.closed-form --temporal-closed-form-kind source-action --format json
number-compiler 2rev10 --seed 196 --nth-power10 80 --no-value --info arithmetic.modular --arithmetic-modular-kind mixed-adic --format json
```

`--info spatial.bank-morphism` emits a compressed output for an authenticated
protected source region. Use `--spatial-pair-bank-position`,
`--spatial-bank-morphism-count` and `--temporal-grammar-period`. For reverse/add,
the pair position is LSD-first; for 2rev10 it is the final outer-to-inner pair
position, including the accumulated border displacement. Unsupported source
halos refuse rather than inferring periodicity from a band mask. Reverse/add also
reports a bounded `inward_harmonic_bank`: five must/may masks for one
source-admitted successor. Unresolved reflected carries remain conditional;
this packet does not certify repeated future forcing.

For 2rev10, `spatial.bank-window` instead reads an exact finite window of at most
64 final pairs. It does not claim temporal pumping or build the full target.

```sh
number-compiler reverse-add --seed 196 --nth-power10 12 --no-value --info arithmetic.modular --arithmetic-modular-kind residue --format json
number-compiler 2rev10 --seed 196 --nth 64 --no-value --info spatial.bank-window --spatial-pair-bank-position 0 --spatial-bank-morphism-count 14 --format json
```

## Event and certificate selectors

Collatz `--events E` selects accelerated odd events from an odd seed, requires
`--info`, and has no ordinary term value. It is exclusive with both term selectors.
Explicit `--radix`, `--output-base`, and `--max-output-bits` are rejected for
this selector because they configure a term output. Event help lists its own
information choices; `metrics` currently applies to term queries only.
Certificate verification is exclusive with term selectors and observation
options. Explicit options belonging to another family or observation are errors.

## Output and observations

The default stdout contains only the exact digits. `--output-base B` selects a
base from 2 through 36. `--format symbolic` requests the existing symbolic term
description. Requested information is a JSON dictionary on stderr. Repeated
`--info` names are deduplicated and evaluated once. `--info temporal` is a
snapshot-only summary: it reports the requested clock and already-published
projection metadata, and lists supported temporal details without activating
them. Detailed packets use namespaced IDs such as `temporal.clock`,
`spatial.stencil`, and `arithmetic.hensel`.

`--format json` writes one stdout object with `family`, `index`, `index_unit`,
`output_base`, `value` and `info`; no information is written to stderr. The value
is a digit string, or null for information-only requests. `--no-value` requires
information and skips term rendering. Metrics describe work performed in this
query. Metrics bypass digit rendering; family-specific construction may still
be required (prime rank/select computes its selected endpoint).

Every CLI information packet carries `family`, `kind` (the requested info name),
`index`, `index_unit`, and `status`. Family-specific values and completion counts
remain separate: physical iterations and accelerated odd events are different
units. Antihydra uses `macro_returns_after_startup`; Collatz terms use
`physical_iterations` and event queries use `accelerated_odd_events`.

Work-counter inventories are emitted only through `--info metrics`. Schema 9
execution metrics use a read-only scalar-ledger snapshot after all requested
work. Reporting never invokes semantic audits or inventory callbacks:
`audit_complete` is false and an unperformed comparison is omitted. The `reporting`
lane records counter extraction size separately from execution work; it does
not measure dataclass-to-dictionary conversion or JSON serialization. Explicit
Python audited metrics remain available.
Families without a live execution ledger omit execution metrics.

### Carry and matrix packet options

The explicit `spatial.carry-gram` reverse/add observation folds the selected
decimal pair field in least-significant-first order. It reports four ordered
carry-inlet responses and five signed correlation polynomials evaluated at
`1 + ε` modulo `ε^3` and 1,000,000,007. The two inlet bits enter from
opposite ends. The coefficients are finite source observations.
At generations 3 and 9, setting `NUMBER_COMPILER_ENABLE_UV_GRAM=1` lets
this observation check the initial decimal pair grammar for a complete
ordered U/V tiling. An admitted source reports the number of skipped
physical ticks in `work.physical_ticks_skipped`. Other sources use the
ordinary Q19 projection under the same resource limits.

```sh
number-compiler reverse-add --seed 599 --nth 3 --no-value --info spatial.carry-gram --format json
```

The following capability table is generated from the CLI registry. `number-theory.root` requires `--defect`; reverse/add and Collatz seed requirements are described above.

`--info temporal.open-ring` demands a finite source-owned inward bank for
`reverse-add` or an open-inlet bank for `2rev10`. Use
`--spatial-pair-bank-position` and `--spatial-bank-morphism-count` to select
its pair window. For `2rev10`, `--temporal-open-ring-lookback` selects 1–32
certified two-step transitions (default 8). Packets explicitly distinguish
finite source admission from unbounded repetition; an unclosed inlet cannot
supply a future periodicity claim. Metrics and ordinary digit output do not
automatically demand this observation.

`--info temporal.matrix --temporal-matrix-steps N` requests a finite
source-guarded transfer beginning at the selected term. `N` counts physical
recurrence ticks, independently of the family's main query index unit. Pair
transfers use `--temporal-matrix-pair-depth`. Packets explicitly identify pair
coordinate order: reverse/add uses lower/LSD then upper/MSD; `2rev10` uses
upper/MSD then lower/LSD. Reverse/add admits depths 1–12; `2rev10` admits
1–16; powered endpoints use bounded point queries into its admitted causal halo. `2rev10`
requires an even horizon because one internal paired action spans two physical
ticks, with powered horizons through 4,096 ticks. Fermat carry transfers use `--temporal-matrix-digit-position`; their
horizon counts ordinary tripling ticks on the selected terminal source, not
successive Fermat indices. The Mahler center is selected from its source width. Coordinate kinds and admitted limits are declared by the family
registry; two equally sized matrices need not have the same state space.

The matrix is published directly under `info["temporal.matrix"]`, separately
from `temporal.macro` and `arithmetic.mahler`. Its finite source and conditional
relation are distinguished, and the packet itself conveys no execution or
infinite-repetition authority. Ordinary output, temporal summaries and metrics
never request these detailed matrix observations.

`--info temporal.matrix.trace` explicitly requests chronological detail under
its packet's `trace` field. A combined matrix and trace request shares one
source admission and observation. `2rev10` traces are bounded to 128 physical
ticks; Fermat and Mersenne traces to 64 steps. Trace demands do not select a
competing execution algorithm. Oversized traces are rejected before construction.

Mersenne source-transfer uses the norm-one matrix associated with the selected
Mersenne value, evaluated through bounded residues. The source exponent may
occupy up to 4,096 bits. Its horizon unit is
`trace-squaring-steps`, not recurrence ticks or successive Mersenne indices.
Neither this transfer nor Fermat's ordinary-tripling transfer supplies a
primality certificate. Both support bounded horizons through 4,096 steps.

For Fermat indices 0–8, `--temporal-matrix-kind negacyclic` projects the
selected source through up to 4,096 ordinary tripling ticks in the ring
modulo `2^W + 1`, where `W = 2^index`. The source fixes the width, so this
view takes no digit-position option and has no chronological trace. The
installed package reads the checked base-three starting residue for the
selected index from the [root proof export](../proofs/isabelle/integration/etale/tripling_roots/Fermat_Tripling_Roots.thy).

```sh
number-compiler fermat --nth 2 --no-value --info temporal.matrix \
  --temporal-matrix-kind negacyclic --temporal-matrix-steps 3 --format json
```

The packet gives the canonical endpoint, the low 32 bits of the wrap
quotient measured from the tick-zero residue, and the signed inlet split.
At index 2 the starting residue is 16. After three triplings, dividing
`16 × 27` by 17 gives quotient 25 and endpoint 7. The packet's proof scope
is this arithmetic observation. Primality uses separate evidence.

`fermat --info number-theory.primality --ordered-carry-windows` adds fixed,
ordered carry samples from the terminal physical-tripling source for Fermat
indices 0–16. It uses bounded radix residues and source periods, without
materializing the power of three or enumerating its period. This is an optional
arithmetic projection: it does not certify the full square-carry cochain or
change an unresolved primality result. Ordinary primality queries omit it.

`2rev10 --info temporal.birth-layers` follows the canonical moving boundary
through a finite source-issued suffix. `--spatial-bank-morphism-count` selects
1–16 retained pairs and `--temporal-open-ring-lookback` selects at most 160
F-steps for this demand. Reported return periods describe the conditional inlet
model; they do not extend the source certificate beyond its checked horizon.
The ordinary `temporal.open-ring` demand retains its 32-F-step limit.

<!-- cli-capabilities:start -->
| Family | Index unit | Parameters | Term information | Event information |
| --- | --- | --- | --- | --- |
| `reverse-add` | `iterations` | `--seed`, `--base` | `temporal`, `metrics`, `temporal.scc`, `spatial.mirror`, `spatial.carry-gram`, `temporal.macro`, `temporal.matrix`, `arithmetic.hasse`, `arithmetic.modular`, `temporal.accumulator`, `temporal.mirrored-diagonal`, `temporal.open-ring`, `temporal.closed-form`, `temporal.stencil`, `spatial.bank-morphism`, `temporal.matrix.trace` | — |
| `coprime-reverse-cut` | `iterations` | `--seed`, `--radix`, `--multiplier` | `arithmetic.continued-fraction` | — |
| `2rev6` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `3rev6` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `2rev14` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `2rev10` | `iterations` | `--seed` | `temporal`, `metrics`, `temporal.matrix`, `temporal.closed-form`, `arithmetic.hasse`, `arithmetic.modular`, `temporal.accumulator`, `temporal.clock`, `temporal.carry-safety`, `temporal.scc`, `spatial.stencil`, `spatial.digit-band`, `spatial.hermite`, `temporal.bank`, `temporal.open-ring`, `temporal.birth-layers`, `spatial.pair-bank`, `spatial.bank-morphism`, `spatial.bank-window`, `temporal.grammar`, `temporal.radix-walsh`, `arithmetic.radix25-shift`, `arithmetic.continued-fraction`, `temporal.matrix.trace` | — |
| `5rev10` | `iterations` | `--seed` | `temporal`, `arithmetic.continued-fraction`, `metrics`, `temporal.bank`, `temporal.scc`, `arithmetic.modular`, `arithmetic.hasse`, `temporal.closed-form`, `temporal.matrix`, `spatial.digit-band`, `spatial.hermite`, `temporal.matrix.trace` | — |
| `xor2rev8` | `iterations` | `--seed` | `spatial.digit-band`, `spatial.hermite`, `metrics` | — |
| `xor3rev8` | `iterations` | `--seed` | `spatial.digit-band`, `spatial.hermite`, `metrics` | — |
| `collatz` | `physical_iterations` | `--seed`, `--radix` | `temporal`, `metrics`, `temporal.scc`, `temporal.matrix`, `temporal.clock`, `temporal.accumulator`, `temporal.diagonal-carry`, `temporal.carry-bellman`, `temporal.carry-hermite`, `temporal.macro`, `temporal.innovation-borrow`, `arithmetic.normalized-residue`, `temporal.matrix.trace` | `temporal`, `temporal.clock`, `arithmetic.modular`, `arithmetic.twisted`, `arithmetic.hasse`, `arithmetic.hensel`, `arithmetic.tropical`, `arithmetic.factor`, `safety.execution` |
| `antihydra` | `macro_returns_after_startup` | — | `temporal`, `metrics`, `temporal.matrix`, `arithmetic.raw-suffix`, `safety.seed-exclusion`, `safety.seed-count`, `safety.seed-range`, `arithmetic.borrow-span`, `safety.ledger`, `safety.certificate`, `temporal.clock`, `arithmetic.modular`, `spatial.tape`, `arithmetic.twisted`, `temporal.spacetime`, `temporal.diagonal-carry`, `arithmetic.hasse`, `arithmetic.gain-hasse`, `arithmetic.normalized-residue`, `arithmetic.hensel`, `arithmetic.mahler`, `arithmetic.continued-fraction`, `temporal.macro`, `arithmetic.tropical`, `arithmetic.factor`, `temporal.matrix.trace` | — |
| `comma` | `oeis_index` | — | `temporal`, `metrics`, `temporal.clock`, `arithmetic.tropical`, `safety.certificate` | — |
| `prime` | `prime_index` | `--start` | `metrics`, `arithmetic.hex-carry` | — |
| `rule60` | `iterations` | — | `metrics`, `number-theory.primality`, `number-theory.factor` | — |
| `rule90` | `iterations` | — | `metrics`, `number-theory.primality`, `number-theory.factor` | — |
| `fermat` | `fermat_index` | — | `temporal`, `metrics`, `temporal.matrix`, `number-theory.primality`, `number-theory.factor`, `number-theory.root`, `temporal.matrix.trace` | — |
| `mersenne` | `mersenne_exponent` | — | `temporal`, `metrics`, `temporal.matrix`, `number-theory.primality`, `number-theory.factor`, `number-theory.root`, `temporal.matrix.trace` | — |
| `comma-branches` | `comma_fork_index` | — | `metrics`, `safety.certificate` | — |
<!-- cli-capabilities:end -->

### Octal XOR reversal

Both commands take a decimal integer seed. They reverse its octal digits
and multiply the reversed value by 2 or 3. Each set bit in that product
flips the corresponding bit of the original value. Tick zero returns
the seed. Output is decimal by default, and `--output-base 8` displays it
in octal.

```bash
number-compiler xor2rev8 --seed 1 --nth 4 --output-base 8
number-compiler xor3rev8 --seed 1 --nth-power10 100 --no-value \
  --info spatial.digit-band --spatial-band-start 0 --spatial-band-count 8 --format json
```

The first command prints `175`. The second returns the eight-digit string
`30000000` in units-first order. A band starts at coordinate zero by
default, has a default length of one, and can include up to 4,096 digits.
Coordinates past the end return zero. The band uses three bits of the
output allowance per digit and both ends of the band must fit the index
allowance. Whole-value requests also observe `--max-state-bits`.
Sources outside the direct readout guards use exact evolution within
`--max-fallback-steps`, which defaults to 4,096.
For band reads from a repeated octal interior,
`NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL=1` permits a bounded spatial
action starting at 512 source digits. It admits up to eight physical
ticks within the existing fallback and state limits. Automatic
selection looks for a repeated interior in sources of at least
16,384 octal digits, with a motif of at most eight digits and at most
32 digits outside its repeated region. Set the flag to `0` to disable
the bounded spatial action. The indexed Cartier and translation paths
have their own source guards.

For an admitted spatial action, `NUMBER_COMPILER_REV8_WORD_RAM=1` lets an
installed native wheel evaluate a block of 8 to 20 columns in one packed
word. The block returns a digit result and outgoing carry for each legal
incoming carry. The existing receiver handles other blocks and requests with
explicit ledger caps.

`spatial.hermite` uses the same band coordinates to report the value and
first derivative modulo 16 of the units-first digit polynomial at `z = -1`
(the coordinate convention is `z = y - 1`). It uses an admitted physical
source action and refuses when no such action covers the request.
[Octal XOR readout scopes](research/xor-rev8.md)

### Primality and factor observations

Family help lists the applicable projection parameters. Primality and factor
discovery run only when explicitly requested. UNKNOWN remains unresolved;
there is no classical primality fallback. A conditional factor result may say
`not_found` for a decided composite; this says nothing about primality.
An undecided special-number factor query reports `unknown` and exits 3.
Printed witnesses retain their
checked integer target and discovery accounting.

`number-compiler fermat --nth 4 --no-value --info number-theory.primality --format json`
reports `prime` with method `fermat-source-signed-rotation`. Isabelle proves
the result in [`fermat_four_source_anchor_prime`](../proofs/isabelle/integration/etale/etale/Fermat_Four_Signed_Rotation.thy).

Fermat index 6 resolves as composite with
`fermat-joint-9-over-5-character`. The verifier checks a short modular
identity that would contradict the behavior of 9 divided by 5 in a prime
ring. The separate base-3 annihilator is available if the joint receipt
fails validation. Both certificates make a decision without supplying
a factor. [Joint-character proof](../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy)

`number-compiler mersenne --nth 11 --no-value --info number-theory.primality --format json`
reports `composite` with method `mersenne-norm-one-character`. The
certificate's `character_replay` reports the checked relations, source norms,
quadratic products and Jacobi signs. That work belongs to the certificate
issuance, with a separate budget and status for an explicit factor request.
[M11 character proof](../proofs/isabelle/integration/etale/mersenne_character/Mersenne_Eleven_Character.thy)

Mersenne index 13 resolves as prime using the checked source divisor
progression. Each prime divisor must equal 1 modulo 26. The only candidates
through the square-root bound are 27, 53 and 79, and none divides 8191.
[M13 divisor proof](../proofs/isabelle/integration/etale/etale/Mersenne_Thirteen_Progression.thy)

### Collatz finite execution safety

Collatz `safety.execution` asks whether any event in the admitted finite prefix fell
strictly below the starting seed. Its exact affine endpoint, Hensel cylinder
and normalized inverse-threshold envelope are included. Events stop at one,
as for the other event observations. A false result only describes this
prefix; it is not a claim about the infinite trajectory. Safety reuses event
discovery, but its demanded threshold construction still costs work.

## Exit status

| Exit | Meaning |
| --- | --- |
| 0 | The requested calculation completed. |
| 2 | Invalid input or an exhausted resource budget. |
| 3 | Requested information remains unknown or unavailable, or the request reached a certified domain boundary. |

With `--format json`, a budget refusal now writes one object to stdout,
for example `{"status":"budget_exhausted","error":{"message":"prime work budget exceeded (--max-prime-work)"}}`.
No scalar, seed list, partial observations or estimated bounds accompany it,
even for multiple `--info` options. In text mode the diagnostic goes to
stderr and stdout stays empty. Invalid flags still produce a usage or
validation diagnostic on stderr. A certified sequence boundary keeps its
existing `unresolved_sequence_boundary` error and exit 3.

## Decimal reverse/add availability

Decimal reverse/add uses the scheduler's authenticated Q19 pair-output owner.
For example, `number-compiler reverse-add --seed 196 --nth 20` emits
`70446464506`. Length, point and streamed output share its completed occurrence;
length reads the admitted extent without rendering digits or replaying a
separate carry history. Metrics-only requests leave that construction lazy.

An opt-in route can advance a repeated pair-sum word directly from its
existing grammar. Set `NUMBER_COMPILER_ENABLE_Q19_SOURCE_STEP=1` to try it.
For the native wheel, `NUMBER_COMPILER_Q19_BORDER_MACRO=1` tries to reuse a
completed response to the same border. With it enabled,
`NUMBER_COMPILER_Q19_BIRTH_MARKER=1` also tries to skip runs with matching
checked digit-growth markers. The original publication owner checks width,
center digit and carry order and resumes exact evaluation at a refusal.

Resource budgets apply to requests at any horizon. Guarded
homogeneous or alternating interiors require a separate whole-endpoint
certificate to supply a value. See [reverse/add research](research/reverse-add.md)
for construction scope.

`--info temporal.matrix --temporal-matrix-kind innovation` reports endpoint-consistent innovation moments from
the completed decimal occurrence. With `--temporal-matrix-modulus M`, it transports
endpoint residues through the issued carry-switch intervals without constructing
the exact endpoint integer or rescanning each successor's complete digit tape.
`--info temporal.stencil` explicitly requests the bounded five-band carry and
signed-borrow diagnostic, subject to `--max-digits` and `--max-output-bits`.
These observations do not authorize repeating a conditional source action.
Neither runs for an ordinary value or metrics-only request.

```sh
number-compiler reverse-add --seed 196 --nth 20 --no-value --info temporal.matrix --temporal-matrix-kind innovation --temporal-matrix-modulus 1009 --format json
```

## Collatz diagonal carry observations

A carry moves a value from one digit column into the next. For example,
adding 8 and 7 leaves 5 in the units column and passes 1 to the tens
column. `--info temporal.diagonal-carry` reads the carry summary for the
requested Collatz prefix.
It reports normalized and physical endpoints separately, including a pending
odd half-step. `--temporal-clock-max-digits` bounds its binary spatial field;
truncated fields are marked incomplete. The packet also reports the aggregate
two-ledger Laurent defect when it fits that bound. This aggregate is not a sum
of historical per-step carry polynomials. A moving-cut reflection is sparse,
including negative exponents, and never pads a word to the temporal index.

Ordinary values, metrics and temporal summaries do not construct these fields.
The finite source-window executor shares its admitted action with endpoint,
clock and demanded innovation consumers; it does not infer an unrestricted
future parity word or a periodic orbit.

```sh
number-compiler collatz --seed 27 --nth 64 --no-value --info temporal.diagonal-carry --temporal-clock-max-digits 256 --format json
```

`--info temporal.carry-bellman` finds the first positive offset at which the
homogeneous ×3, ×5 and ×15 carries on the centered source `x + 1` are
simultaneously even at all requested binary cuts.
`--temporal-bellman-cuts` accepts comma-separated cut positions.
`--temporal-bellman-horizon` counts normalized odd steps from the selected
endpoint. The source must force the entire odd interval from a completed
normalized step. The packet reports the corresponding physical horizon and
first physical offset, using two physical ticks per odd step.
The `corrected` field applies the moving correction `−2^t` to the ×3
lane and reports the first aligned event with the ×5 and ×15 lanes.
It also reports the low bits of the scaled physical numerator
`3^t (x + 1) − 2^t` at the requested horizon. Both event results share
the same source and cuts.

```sh
number-compiler collatz --seed 7 --nth 2 --no-value --info temporal.carry-bellman --temporal-bellman-cuts 2,3 --temporal-bellman-horizon 2 --format json
```

`--info temporal.carry-hermite` asks for one weighted carry coefficient at
an admitted odd Collatz endpoint. The comma-separated
`--temporal-hermite-demands` gives alternating port and binary cut numbers.
Ports 0 through 3 are the corrected ×3 and homogeneous ×3, ×5 and ×15
carries. Port 4 selects the staged wrap, and ports 5 through 7 select the
corresponding output bits. `--temporal-hermite-start`,
`--temporal-hermite-stride-log`, and `--temporal-hermite-levels` describe
exponents `start + 2^stride_log * q`, for `0 <= q < 2^levels`.
`--temporal-hermite-order` selects the binomial weight and
`--temporal-hermite-sigma` accepts 1 or -1. The entire section needs an
issued all-odd future and a complete, canonical Cartier section. Invalid or
unadmitted requests fail rather than extending the physical trajectory.

```sh
number-compiler collatz --seed 340282366920938463463374607431768211455 --nth 0 --no-value --info temporal.carry-hermite --temporal-hermite-demands 1,134,2,134 --temporal-hermite-start 4 --temporal-hermite-stride-log 4 --temporal-hermite-levels 1 --temporal-hermite-order 2 --format json
```

## Antihydra arithmetic and physical observations

The literal machine reads one tape cell, may overwrite it, and moves the
head one cell per step. A physical return is when it reaches the next
designated tape section. Use the arithmetic value for the number sequence
and the physical observations for the head, tape, and moves.

### Arithmetic values

The ordinary value is the total arithmetic state `H`. For example,
`number-compiler antihydra --nth 0` prints `8`, and `--nth 1`, `--nth 2`
and `--nth 3` print `12`, `18` and `27`. Each update is `floor(3H/2)`.
The index is zero-based and agrees with `A386792`. The JSON index unit
`macro_returns_after_startup` names this arithmetic index.
A physical return at that index requires a live machine and a safe ledger
through the requested prefix. [Arithmetic and ledger theorems](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Family_Iteration.thy)

At the end of the eleven-step blank-tape startup, the left mark run is
empty and the right run has length four. At a live two-run section with
right-run length `b`, the arithmetic coordinate is `H = b + 4`.
The excess over startup `x = H - 8` starts at zero and updates by
`floor(3x/2) + 4`. The Mahler coordinate `D = H - 1` starts at seven and
updates by `floor((3D + 1)/2)`. [Startup and section encoding](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Macro_Grammar.thy)

The ledger starts at zero, adds 2 on even `H`, and subtracts 1 on odd
`H`. The arithmetic sequence continues through a negative ledger.
`safety.ledger` and `arithmetic.modular` use the arithmetic owner without a
physical clock roof.

[Arithmetic contract](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Arithmetic_Release.thy)

### Raw powers of fifteen

```sh
number-compiler antihydra --nth 7 --no-value --info arithmetic.raw-suffix --suffix-width 7 --suffix-split 3 --format json
```

This reads the last seven decimal digits of 15⁷, including the leading
zero in `0859375`. The split counts three digits from the right. Multiplying
375 by 15 sends carry 5 across the split. The entire suffix sends carry
1 to the left and becomes `2890625`. The two matrices for each string
append the digit-plus-one factors from left to right, modulo 5 and 25.
These are raw powers. The physical Antihydra correction and ledger have
separate observations.

Use a width from 7 to 128 (default 7), an interior split (default 1)
and an exponent at least the width with at most 4,096 bits.
`--max-observer-terms` bounds phase arithmetic and digit folds.
Use `--no-value` to avoid requesting the ordinary term.

### Checking a finite exclusion

```sh
number-compiler antihydra --nth 46 --seed-bits 32 --exit-limit 76 --no-value --info safety.seed-exclusion --format json
```

Check when each surviving positive seed below 2³² first loses its last
possible fractional input. Here 11,906 survive depth 46. The last failure
is at 76 for seed 3,097,089,134. With a limit of 75 at least one remains
unresolved. The first and last exits describe the survivors only.
Ties for the last observed exit select the smallest seed. If no survivor exits,
the packet omits the exit depths and seed. The upper endpoint is excluded.

For example, with `--nth 3 --seed-bits 3 --exit-limit 7`, four of seven
positive seeds survive depth 3. By tick 7, five have been excluded and
two remain undecided. The last observed exit was at tick 6.
The request now exits 3 with `status: unknown` and `completion: incomplete`.
An undecided seed has no safety guarantee. Other completed observations in
the same request remain available. Text mode sends the same information
fields to stderr.

The fields `total_positive_seeds`, `initial_depth_survivors` (also
`positive_count`), `excluded_through_horizon`, `undecided` (also
`unresolved`) and `continuation_horizon` distinguish the two stages.
When a survivor exits, `last_observed_exit` records the latest such tick.
Only complete exclusion with an observed exit supplies
`certified_worst_case_exit` and its compatibility field `last_exit`.
For the seven-seed example, tick 12 completes exclusion and returns exit 0.

Use 1–56 seed bits, an admission depth from that bit count to 90, and
an exit limit between the depth and 190 (default 190). Work and storage
limits can refuse the request before enumeration finishes. A refusal
does not establish exclusion. The native path streams left words against
packed right records. For long continuations it can check eight ticks
at once. A rejected block is checked one tick at a time from its inlet
to identify the first failure. Native results count table construction
steps (`atlas_setup`), lookups (`atlas_probes`), accepted blocks
(`atlas_jumps`) and individual ticks (`scalar_steps`). Each accepted
block advances eight ticks for one lookup. Python uses the sorted list and independently
checks the finite guards. Neither result classifies the blank machine.

For sparse windows the native solver groups possible endings before
constructing right records. For example, at `--seed-bits 28 --nth 46`
it joins two 20-tick prefixes with six remaining ticks. It checks the
exact circular interval and fractional cutoff for each candidate.
The requested depth stays 46. The flat scan remains available for
dense windows and when the directory would exceed the storage budget.

Native `split` gives the left prefix length. In the sparse case,
`right_prefixes` counts shorter inputs, `right_words` counts reconstructed
records, and `occupied_buckets` counts nonempty groups. The solver inspects
`bucket_inspections` entries, including those outside the exact window.
Only entries inside it count toward `raw_hits`. The reserved arrays in
`bucket_scratch_bytes` already include the live records in `packed_bytes`.
For larger sparse jobs the solver tracks how many leading digits still
match the greedy boundary. It looks up the corresponding fractional
limit and its rank. The `kneading_setup` field counts the charged
boundary and rank preparation steps, with zero for a direct walk.
These counts depend on the split. Compare survivor and exit results at
the same seed bound, depth and limit.

### Counting finite survivors

```sh
number-compiler antihydra --nth 46 --no-value --info safety.seed-count --seed-bits 32 --format json
```

This counts 11,906 positive seeds below 2³² with a nonempty fractional
interval after 46 steps. The four-quarter merge keeps a moving window
and its wrap prefix. It charges setup, keys, a push, pop and splice for
each possible pair, and each window test against `--max-observer-terms`.
The heap counters report actual operations within that reservation.
Insufficient work or storage causes refusal. A positive count says
nothing about the existence of an infinite continuation.
When the four-quarter setup exceeds the work budget, a supported sparse
join counts accepted pairs without collecting or sorting seeds. Use
`safety.seed-range` for the sorted list.

### Finite seeds and binary carry ports

```sh
number-compiler antihydra --nth 3 --no-value --info safety.seed-range --seed-bits 3 --format json
number-compiler antihydra --nth 9 --no-value --info arithmetic.borrow-span --borrow-cut 9 --borrow-width 3 --format json
```

The first command finds the positive centered seeds below eight that admit
some fractional part staying strictly below one half through three steps.
It returns 1, 4, 5 and 6. Use `1 <= seed-bits <= nth <= 4096`.
The split index charges setup branches and search visits against
`--max-observer-terms` and each returned seed against `--max-output-bits`
at the declared width. When building and searching the two full banks risks exceeding the work budget,
a sparse join can reuse one shorter prefix bank on both sides. It rotates
a mask of allowed suffixes, checks both neighboring buckets including wrap,
then checks each candidate against the exact integer and fractional bounds.
The work limit counts source branches, attempted joins, bucket records,
suffix tests, mask probes and inspected pairs. To request a larger list,
set an explicit output allowance. For example, 44-bit seeds at depth 66
require 6,869,940 output bits. The default output budget refuses this list.

For one specified fractional tail, use the
`finite-safety` detail of `safety.ledger`.

The second command subtracts the floor correction from the raw product
at binary positions 9 through 11. It returns chunk 3 with incoming borrow
0 and outgoing borrow 1, plus the low three bits of each product carry at
both cuts. Positions count from zero in the scaled value `10^n H_n`.
The request requires a safe ledger prefix, at most 4096 returns and
`borrow-cut + 2 * borrow-width <= 4096`. See the
[finite window and carry examples](research/antihydra-mahler.md#joining-two-finite-windows).

### Physical receipt

The physical receipt covers the third live return from blank tape.

```sh
number-compiler antihydra --nth 3 --no-value --info safety.certificate --format json
```

The result has `H=27` and ledger 6 at state E reading a blank. The
head is at cell 17, and the marked cells are the inclusive ranges
`[-13,-8]` and `[-6,16]`. Coordinates measure distance from the initial
head, with right positive. The clock records 201 left moves and 218
right moves, for 419 physical ticks including startup.

Use `--physical-certificate PATH` with the same observation to verify a
copy of the receipt. It must match the requested index and checked
release, including its machine and proof identity. A changed file exits
with code 2. An index with no packaged receipt reports `unknown` and
exits with code 3. The receipt concerns one finite live execution.
[Physical release theory](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Release.thy)

### Carry fields

`--info temporal.diagonal-carry` projects the raw multiplication and corrected
physical carry fields from that same authenticated arithmetic endpoint.
`--spatial-width 0` requests every significant column; a positive width requests
a bounded prefix. `--max-observer-terms` and the query's resource budget apply
before field allocation. The packet carries eleven lanes in 32-bit column slots,
with explicit lane offsets and widths; large packed words use the common exact
hexadecimal integer encoding. It does not retain intermediate temporal rows.

The raw floor of `(3/2)^n * a(0)` differs from iterating the physical integer
floor. The returned correction keeps them distinct. Its scope is the
requested arithmetic value.
Ordinary value, ledger and temporal-summary requests do not construct the field.

### Physical clocks

If a request crosses a discovered halt, the physical observations report an
unavailable result with the actual halt boundary. The halt records the state,
head, tape, and move counts at the first undefined transition.
[Blank-run refinement](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Return_Refinement.thy)

The clock reports physical moves, including startup. Request it alongside
the arithmetic value to see both coordinates. The compatibility Python
entry points `run()` and `CylinderEngine.execute()` use the same physical
semantics.
[Clock theorem](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Cylinder.thy) ·
[Physical machine and arithmetic scope](research/antihydra-mahler.md)

## Dyadic residue queries

### Selected gain coefficients

`antihydra --info arithmetic.gain-hasse` reads one coefficient of
`P_T(3+z)` modulo `2^w`. The selected index is `T`, and
`--arithmetic-gain-order` chooses the power of `z` (default 0).
`--arithmetic-gain-coordinate total` uses `P_T(3) = 2^T H_T`.
Choose `excess` for `P_T(3) = 2^T (H_T-8)`. These are scaled
numerators. The tape Hasse observation and the normalized integer
residue have separate contracts.

```sh
number-compiler antihydra --nth-power10 100 --no-value --info arithmetic.gain-hasse --arithmetic-gain-order 9 --arithmetic-gain-bits 96 --format json
```

The receiver uses an authenticated prefix of at most `w` arithmetic
steps and contracts the rest at the requested order. Near the top degree,
even fewer source steps can contribute. Order and horizon each allow up
to 4,097 bits. Precision is 1 through 128 bits (default 32). The bounded
arithmetic source still observes `--max-steps` and `--max-state-bits`.
`--arithmetic-gain-max-work` can tighten the default cap of 1,000,000
charged units. The packet reports the selected algorithm, prefix size,
coefficient terms, odd-factorial steps, block reads, and charged work.

### Certified cyclic normalized residues

`arithmetic.normalized-residue` reads a low binary band after
`--arithmetic-normalized-steps` steps (default 0). Specify 1 through
4,096 bits with `--arithmetic-normalized-bits` (default 32).

```sh
number-compiler collatz --seed 1 --nth 0 --no-value --info arithmetic.normalized-residue --arithmetic-normalized-steps 5
number-compiler antihydra --nth 0 --no-value --info arithmetic.normalized-residue --arithmetic-normalized-steps 3
```

Collatz reads from the seed (`--nth 0`). Each odd normalized step
combines `3x+1` with the first halving, so the sink motif is
`1 → 2 → 1` and the first command reports 2. The existing fixed-tail
3-border source can also admit a finite cut. Antihydra anchors the
readout at the centered value `D=H-1` of the selected arithmetic index.
From `D=7`, the checked motif supplies the first three centered steps
`7 → 11 → 17 → 26`. A requested cut beyond the certified valuation
reports `unknown`. Ordinary Collatz ticks and Antihydra values keep
their existing meanings.

### Reversal residues

For reverse/add, `2rev10`, and `5rev10`, the `dyadic` modular view returns
the remainder after division by `2^bits`. Set the precision with
`--arithmetic-dyadic-bits` from 1 through 128. The default is 18 bits.

```sh
number-compiler 2rev10 --seed 1 --nth 300 --no-value --info arithmetic.modular --arithmetic-modular-kind dyadic --arithmetic-dyadic-bits 18 --format json
```

Admitted seed-one `2rev10` requests can use the correction certificate for
up to 18 bits. Source and resource guards govern admission. Other `2rev10`
requests use the exact term projection. Reverse/add uses its exact modular
projection, and `5rev10` reads the exact endpoint. [Proof and executable scope](proofs.md#dyadic-reversal-readouts)

## Budgets and proof scope

`--max-output-bits` controls value output and defaults to 1,000,000.
Antihydra's `--max-steps` and `--max-state-bits` default to 4,096;
`--max-observer-terms` defaults to 1,000,000 projection operations.
Applicable observation defaults remain 4,096 for the event-selector
`--max-events`, the clock-specific `--temporal-clock-max-events` and
`--temporal-clock-max-digits`, and reverse/add's `--max-digits`; 1,000,000 for
`--max-candidate-bits`; and 4,096 for `--max-factor-products`. Index admission has its separate `--max-index-bits`
limit described above. These are admission limits, not a
promise of inexpensive arbitrary-size jumps.

The budget flags limit the work a request can perform. Each certificate
describes what was checked for that request.
[Current release gates](release-status.md) · [Proof index](proofs.md)

## Prime rank/select resource limits

Prime queries discover a consecutive prime prefix through the exact square-root
boundary using the shared Legendre count DAG. Short relative queries with
`--start` at least 10,000 and `--nth` at most 128 can scan candidates in
the coprime residue classes modulo 210. Each scan batch uses the committed
factor prefix to test its candidates in increasing order. Other queries use rank
descent and retain intermediate count states across ranks.

```sh
number-compiler prime --nth 1000 --info metrics
number-compiler prime --nth 0 --start 10000 --max-prime-states 131072 \
  --max-prime-work 1000000 --max-prime-stages 4096
number-compiler prime --nth 10000 --prime-count-mode balanced
```

The optional native prime count kernel supports `--prime-count-mode balanced`
and `hybrid`. Build it with `NUMBER_COMPILER_BUILD_NATIVE_PRIME=1`; requesting
one of those modes without the kernel reports an error. On Linux x86-64 with
the kernel installed, `auto` selects balanced counting for zero-based indices
4,097 through 1,000,000, starts below 2²⁴, and the default prime budgets.
Other requests, including requests without the extension, use the source-owned
rank path. `legacy` always selects that path. A native budget refusal remains
a refusal. The spatial wheel consumer admits a complete band when its
fixed-depth or periodic source guard holds, and retains exact refinement for
remaining intervals.

These positive prime-only limits default to 131,072 completed DAG states,
1,000,000 charged work steps, and 4,096 factor stages (including seed 2).
Refusal returns exit code 2 without a fallback. Work counts DAG-frame visits,
factor appends, rank and discovery admission, and wheel probes and trial divisions.
Cache hits count reuse that avoids scheduling or
evaluating a state, not every backing-map read. Operand-bit work sums accounted
operand widths; neither counter is a timing or bit-operation bound. `prime_retained_entries` reports the states
and factors retained at query completion before disposal; the memo and factors
are released when selection returns. `prime_peak_pending_frames` reports local
traversal storage. Historical `prime_block_compilations` now counts finite window
rank queries; `prime_max_block_length` retains its odd-window units. The Python
selector's `leaf_length` argument remains an initial-window hint (default 8).
Rank descent ends at one candidate. The initial size uses four times the requested
rank, with exact doubling when necessary. It assumes no prime-density bound.

This finite production bridge does not establish cheap unbounded prime-stage
discovery or the unresolved cross-family terminal and powered-construction proofs.

### Ordered hexadecimal carry comparison

`arithmetic.hex-carry` compares two ordered hexadecimal multiplications
using the consecutive prime source starting at 7. The observation starts
from 2. At each prime it sorts the previous swapped result's nonzero
nibbles in ascending most-significant order and compares that word with
its positionwise `1` ↔ `B` swap. The swapped product supplies the next row.
The bounded observation accepts `--start 7` and zero-based ranks 0–1,024.

```sh
number-compiler prime --start 7 --nth 14 --no-value --info arithmetic.hex-carry \
  --prime-hex-carry-mode paired --format json
```

Both products include the terminal high carry. The packet gives both
ordered matrices modulo 5 and 25 in row-major order, using the nibble
itself as the continued-fraction coefficient. Matrix order is
most-significant first while physical carry moves from the units end.
The default `auto` mode uses exact multiplication and digit folds for short
reads. On Linux x86-64 with the native extension, it batches 128 or more
unrequested rows in order and builds the two requested products at the end.
A short continuation uses the literal path again. When the native sieve
is available, the owner checks each ordered batch of up to 64 factors
against the remaining odd candidates and the original trial-division
work charges. `native_factor_segments` counts verified batches. A missing
kernel or insufficient scratch space keeps scalar discovery available. Use `literal` to request
direct multiplication throughout.
For long requests, `paired` advances unrequested rows by their exact swapped
digit populations and constructs the ordered products at the requested row.
`histogram_only_steps` reports the prefix steps that used this projection.
The experimental `paired-native` mode uses a bounded native histogram step
when the extension and supported word sizes are available, otherwise it uses
the same portable step. `native_histogram_steps` counts native calls.
The experimental `paired-window` mode composes bounded source-issued prime
windows in native code when available; otherwise it follows the same exact
histogram fallback. It still acquires each prime and builds one transfer per
factor; batching reduces Python/native crossings. Its window counters report
admitted batches and factors, not an unopened interval or a temporal jump.
The explicit `paired` mode powers repeated emits once both carries are
fixed and lifts a pair modulo 25 only when its actual digits agree modulo
5. Other pairs use exact separate products. Work counters count carry
updates, rejected input positions, and matrix fragments. Prime selection
without this observation continues to use its existing rank route.

## OEIS commands

`number-compiler --list-families` lists the supported OEIS identifiers and named
families. An identifier accepts any letter case. Pass `--nth N` or
`--nth-power10 K` using the published coordinate. JSON reports the canonical lowercase identifier in `family` and identifies
the coordinate in `index_unit`.

<!-- cli-oeis:start -->
| Command | Offset | Exact value |
| --- | ---: | --- |
| `A000040` | 1 | One-based prime rank, starting at 2. |
| `A000215` | 0 | Fermat numbers by index, starting with 3. |
| `A000225` | 0 | Mersenne numbers by exponent, including 2^0 - 1 = 0. |
| `A000351` | 0 | Powers of five by exponent, including 5^0 = 1. |
| `A000720` | 1 | Number of primes less than or equal to the index. |
| `A006577` | 1 | Ordinary Collatz ticks to the first 1, with the index as the seed. |
| `A006960` | 0 | Decimal reverse/add from 196, including the seed at index 0. |
| `A008884` | 0 | Physical Collatz trajectory from 27, continuing through 1, 4, 2. |
| `A036447` | 0 | Double then reverse decimal digits, starting from 1. |
| `A045539` | 0 | Multiply by five then reverse decimal digits, starting from 1. |
| `A367620` | 1 | One-based Comma sequence, starting from 20. |
| `A386792` | 0 | Antihydra arithmetic state from 8, indexed by arithmetic returns. |
| `A400003` | 1 | One-based smaller/larger fork choices on the source-20 safe path. |
<!-- cli-oeis:end -->

```sh
number-compiler A000040 --nth 1
number-compiler a000720 --nth 100000
number-compiler A045539 --nth 5 --format json
number-compiler A000225 --nth 0
number-compiler A000351 --nth 3
number-compiler A006577 --nth 27
```

The numbered commands accept value and JSON output, `--output-base`,
`--max-output-bits`, `--max-index-bits`, and `--info metrics`.
Metrics on A036447 and A045539 describe their source term before the exact
division. The zero boundary of A000225 reports its direct source work as
unavailable. Fixed source flags shown in the
command's help accept their declared value. Use named families for
family-specific observers, symbolic output and alternate seeds or radices.
A367620 retains the Comma term observations and resource controls. A400003
uses the fork coordinate described below.

For A036447 and A045539, the adapter takes the seed-one live term at tick
`N + 1` and divides by 2 or 5 exactly. This changes the operation order to
multiply first and then write the decimal digits backwards. The normal physical
step and state budgets still apply. A006577 uses the index as its seed and
counts individual Collatz steps through the first 1. It returns 0 for seed 1
and 111 for seed 27. The route refuses a query if it cannot certify a first
hit within 4,096 ordinary steps and 4,096 state bits. A008884 indexes the
trajectory from seed 27, including the subsequent cycle `1 → 4 → 2 → 1`.
A000351 returns the decimal source value `5^N`, including 1 at index 0.
It admits the requested full row against the powers-of-five source limit of
4,096 and the output bit budget before requesting its packed digits.
A repeated read by the same source can return its authenticated packed row
directly. Separate CLI requests acquire their own source rows.
A386792 reports the arithmetic sequence starting at 8.
[Antihydra index and tape outputs](#antihydra-arithmetic-and-physical-observations)

The [pinned OEIS references](../tests/support/oeis/README.md) also cover these
distinct questions. They remain offline test data.

| Reference | Why it stays a test reference |
| --- | --- |
| A000043, A000668 | These enumerate Mersenne-prime exponents and values by rank. The supported Mersenne calculation takes an exponent directly. |
| A065318 | Each row selects a seed whose first decimal reverse/add palindrome occurs at tick 24. The CLI can search from a supplied seed. Indexed selection over those seeds needs a separate ranked producer. |

## Comma terms and forks

<a id="a367620-global-provider-admission"></a>

`comma --nth N` and its case-insensitive A367620 alias count terms from 1
on the infinite decimal path beginning at 20. Both report `oeis_index`.
The named command reports `family=comma`. A367620 keeps the existing
`family=a367620` identifier and term options. It rejects `--seed`, `--base`, `--radix`, `--start` and `--events`.
Construction budgets are `--max-comma-states` (131,072) and `--max-comma-work`
(1,000,000); stricter resource limits still apply.

Value requests use the registered source-cycle v4 release artifact. The theorem
[`comma_source_cycle_release_checked`](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy)
checks the unique source-20 path, compiled writer and export contract. The
[Comma release gate](../devtools/cutovers/README.md) describes the artifact and
installed-wheel checks. Requests fail closed with
an `unresolved_sequence_boundary` error if the required admission or artifact
is unavailable or invalid. The following forms query the admitted sequence.

```sh
number-compiler comma --nth 1
number-compiler comma --nth 20000 --info temporal.clock
number-compiler a367620 --nth 412987860 --info safety.certificate --format json
number-compiler a367620 --nth 20000 --no-value --info safety.certificate --info metrics --format json
```

The safety.certificate packet distinguishes `runtime_verified` from
`isabelle_instance_checked`. Only an exact artifact registered against the
global kernel release contract can authorize values; metadata or a checksum
alone cannot. `--info metrics` alone never initiates certificate verification
or arithmetic. Metrics remain read-only schema 9.
The `comma` metrics lane reports indexed reads, decoded blocks and writer
work when the source owner publishes those measurements. The lane is omitted
until the owner supplies counters. [Comma mathematics](research/comma.md)

Set `NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX=1` to request the guarded
weighted clock from the first selected northern child at index `412987860`.
When admitted, it uses the source-cycle graph and normalized sector actions
to locate the cut and its surrounding fork. The clock packet and its value
use the same source receipt. Queries before that boundary and requests outside
the guarded resource scope retain the existing exact path or refusal.
With the setting unset, literal queries can build the prepared CRT clock
starting at the first query after the checked fork, index `143710993553`.
An existing source owner can reuse the clock for value, clock, and relative
Entry queries. Set `0` to disable optional literal acceleration. Compressed
index grammars use the same prepared clock under their own resource limits.

### Compressed Entry cuts

`--entry-cut WRAPS,OFFSET` selects the term at an offset from the checked
Entry at exponent `929 + 924*WRAPS`. Wrap zero selects the first such Entry.
The four-component form `WRAPS,COEFFICIENT,EXPONENT,COLLAR` gives the exact
offset `COEFFICIENT*10^EXPONENT + COLLAR` with a signed collar. The coefficient
and collar magnitudes fit 128 bits. The wrap count and offset exponent fit
4,096 bits, subject to the supplied `--max-index-bits` limit on the transmitted
coordinates.

```sh
number-compiler comma --entry-cut 1,7,900,-41 --entry-band 893,16 --info metrics --format json
```

The band uses units-first decimal positions. A JSON response retains the
compressed Entry address as its index. Omit the band to render a feasible full
decimal result under the output cap. The source owner checks the Entry phase,
offset, and headroom against the checked Entry receipt. It authenticates the
five demanded round blocks without folding the absolute elapsed clock.
When the guarded weighted clock is issued, an absolute origin for the Entry
is projected from that same clock and its ordered return advances the exponent
by 924.
An address that crosses into the germ reports
`unknown` and exits 3. The regular `--nth` selector continues to accept
ordinary absolute indices and their exact fallbacks.
[Checked Entry result](../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy)

For a supported sparse Entry, the source packs its two bounded edges once.
The signed carry determines the intervening zero or nine span. Subsequent
cuts through the same source use that action directly, including across a
seam. The band, point, stream and decimal render use the same source lease.

On a wheel built with `NUMBER_COMPILER_BUILD_NATIVE_COMMA=1`,
`NUMBER_COMPILER_ENABLE_NATIVE_COMMA=1` selects the native decimal tile
receiver. Eligible mixed words and seams use packed SIMD on x86-64 and ARM64.
Homogeneous zero or nine runs can be emitted directly. An admitted mixed
word serves digit, band, stream and render demands through the same
revocable source lease. Existing work and state limits apply to both native
and scalar receivers.

### Fork choices

`comma-branches --nth N` and its case-insensitive A400003 alias count
only forks, starting at 1. Both report `comma_fork_index`. At a fork, the two possible next terms have a
smaller and a larger child. The choice that continues along the proved path
is encoded as 0 for the smaller child and 1 for the larger child. Fork 1
chooses 0, and the choices repeat every 314 forks. The decoder uses the
checked entry and ordered cycle in the same source-cycle export. A branch
request does not compute the corresponding term or replay earlier forks.

```sh
number-compiler comma-branches --nth 1
number-compiler A400003 --nth 3 --format json
number-compiler comma-branches --nth-power10 100 --info metrics
```

The branch commands accept `--info metrics` and `--info safety.certificate`.
They use the same Comma state and work limits as term requests. With
`--no-value`, the certificate reports the registered proof and leaves
`runtime_verified` false. A value request verifies the demanded cycle block.

A400003 is the current OEIS identifier. The older identifier A399179 occurs
in historical records. The branch coordinate leaves the established A367620
term numbering intact, including the difference at the first fork.
[OEIS renumbering notice](https://oeis.org/wiki/Deleted_sequences) · [First-fork term indices](research/comma.md#first-fork-index-discrepancy)

## Homogeneous growth projections

This view tracks the size of a multiplier built from the steps. For
example, a factor of 3 followed by division by 2 gives a multiplier
of 1.5. Its size can differ from the size of the final number because
the steps also add offsets.

Collatz's requested `temporal.clock` value includes `homogeneous_growth`, with exact
`growths=H`, `halvings=D`, `radix=10` and
`homogeneous_radix_order=floor(H log10(3) - D log10(2))`.
Antihydra's requested `arithmetic.mahler` associated action uses the same fields with
`H=D=R`, derived from its admitted return extent. This is the homogeneous
multiplier's radix order, not the endpoint's digit width or a safety result;
source offsets, caps and existing clock meanings remain separate.
These projections use certified rational bounds, and a precision/work refusal
never returns an approximate result. Digit-only and metrics-only queries do
not request them. There is no growth-word selector.

The physical Collatz `temporal.clock` packet also includes `width_tape`. When the
admitted run or exact cycle already supplies its width walk, this reports
binary (`radix=2`) source/target widths and the relative displacement and
prefix extrema in `blank`. It is `null` when an applied macro has no retained
width-walk certificate. Reading it never starts another trajectory or tape
compiler. It is not a complete carry tape or a decimal-width projection.


## Reverse boundary certificates

Decimal `reverse-add` accepts `--info temporal.macro`. With
`--no-value`, this requests only a source-bound boundary certificate: unanimous
width and edge digits across all admitted unknown-interior carry branches.
It never certifies the complete future integer. Window precision is tried at
2, 4 and 8 digits under bounded construction resources; an unsupported narrow
source or ambiguous continuation reports `unavailable` with exit 3.

Value output and `temporal.macro` may be requested together. Both use the same
admitted source workspace and carry-prefix summaries; the observer does not
decode the source or scan its interior again. Its future relation still retains
both possible unknown carries, so it does not authorize full-integer jumps.

```bash
number-compiler reverse-add --seed 10001 --nth 1 --no-value --info temporal.macro --format json
```

Nondecimal `--base` is rejected for this observer. `2rev10` is also a public
sequence family. It currently has no `temporal.macro` registry entry because
the term does not publish a reusable occurrence cursor; deriving one by
advancing adjacent actions would make a summary demand perform future work.
Its typed border occurrences appear only in an explicit
`temporal.matrix.trace` request. The reverse/add `temporal.macro` observer
remains the separate finite boundary-window certificate described above.
Both trace families use shared typed border identities and exact-join
contracts, while their source issuers, guards, clocks and recurrence laws
remain family-owned. An observed finite return or burst does not certify that
it repeats after its authenticated source interval.


## More Collatz observations

### Collatz accumulator action

`collatz --info temporal.accumulator --temporal-accumulator-modulus M` requests the residue of the original
source plus its completed **normalized** successors. An odd normalized step
includes its forced division; it consumes two physical ticks. An unmatched
final odd physical tick is reported by the pending phase and is not added as
a normalized successor. The selected `--nth` index remains physical time.
The modulus defaults to 257. This observer uses the same admitted root image
as a requested value and is not constructed for ordinary value/clock queries.

```bash
number-compiler collatz --seed 27 --nth 16 --no-value --info temporal.accumulator --temporal-accumulator-modulus 49 --format json
```

Joint affine coefficients are budgeted even when only a modular output is
requested. This does not promise cheap arbitrary-horizon accumulator queries
or use a bounded Moore observation class as an endpoint cache key.

### Collatz guarded innovation observations

`collatz --info temporal.macro` reports the first guarded boundary macro
actually executed by the source-image constructor. `--info temporal.innovation-borrow`
requests the signed normalized second-innovation tape for the requested prefix at an odd
modulus between 3 and 4096 (default 257). It also reports bounded radix-6 and
radix-10 position spectra when the admitted return supports them. These
spectra describe certified return sources, not a prediction of an unknown
parity itinerary. Both may accompany a value request.

```bash
number-compiler collatz --seed 2174 --nth 13 --no-value --info temporal.innovation-borrow --temporal-innovation-borrow-modulus 49 --format json
```

The tape is selected from the authenticated run grammar, including admitted
mixed-word repetitions and exact cycles. Its finite input-driven Moore machine
keeps both possible next parity inputs; the arithmetic producer supplies the
actual input. Signed, borrow-punctured and carry-punctured machines are separate
observation quotients. They do not establish an autonomous finite quotient of
all future Collatz branches. Physical ticks, completed normalized steps and a
pending odd half-step remain separate.
These information requests do not demand the whole chronological accumulator;
add `--info temporal.accumulator` when that output is needed. Ordinary value requests
do not construct the modular Moore observer.

Finite-horizon Moore IDs authorize reuse of the declared output word only at
that horizon. They do not identify endpoint or width actions. Guarded arithmetic
macros separately authenticate their source cylinder and physical duration.

The `6305R` packet distinguishes macro-wide `physical_ticks` and
`normalized_symbols` from `return_physical_ticks` and
`return_normalized_steps`. The latter arrays exclude entry and exit transfers:
a return with zero tail `j` consumes `j+4` physical ticks and `j+2` normalized
steps. Guarded `0563` and `26847` actions likewise include the final division
needed to complete their normalized boundary. Shorter requests retain their
exact physical endpoint instead of rounding up to a macro boundary.


## Typed Python queries

Use `NumberCompiler.project(query)` for lazy projection, `nth(query, max_bits=...)`
for bounded integer output, and `project_digit(query, coordinate)` for a single
radix digit. Coordinates follow the selected family's existing radix convention.
The exported frozen query records carry only execution parameters; event and
certificate-verification requests are separate variants. Optional observations
and compact-index presentation do not become mathematical query coordinates.

```python
from number_compiler import CollatzTermQuery, NumberCompiler

compiler = NumberCompiler()
query = CollatzTermQuery(8, seed=27, radix=2)
assert compiler.nth(query) == 71
assert compiler.project_digit(query, 0) == 1
```

For `2rev10` and `5rev10`, `compiler.project(query).read_digit_band(start,
count)` returns a tuple of physical decimal digits, starting at the
zero-based units coordinate `start` and proceeding toward the most
significant digit. The `2rev10` CLI accepts a single digit coordinate
through `--info spatial.stencil --spatial-stencil-position`.
[Source-issued digit bands](research/rev10.md#source-issued-digit-bands)
describes when these queries can avoid building the output word.

`Xor2Rev8TermQuery` and `Xor3Rev8TermQuery` read octal coordinates. For
example, these calls return the units digit and the first four digits of
the seed-1 `xor3rev8` orbit at tick \(10^{100}\).

```python
from number_compiler import NumberCompiler, Xor3Rev8TermQuery

term = NumberCompiler().project(Xor3Rev8TermQuery(10**100, seed=1))
assert term.digit(0) == 3
assert term.read_digit_band(0, 4) == (3, 0, 0, 0)
```

Projected Comma terms also accept `read_digit_band(start, count)` in
units-first order. A band extends with zeros beyond the term's width.
The ordinary decimal CLI uses a source-issued run where available.
Other bases use the exact conversion. To enable the factored first-wrap
readout for ordinary integer digit and band requests, set
`NUMBER_COMPILER_ENABLE_COMMA_RATIONAL=1` before using the Python term
owner.
[Decimal readout scope and guards](research/comma.md#decimal-digits-from-a-checked-cut).

The family registry supplies parser options, capability documentation and lazy
execution/observation adapters. Help does not import family engines. Query
constructors reject invalid external integers, including Booleans; cache admission
still checks source, generation, budget and consumer authority. JSON serialization
copies demanded packets, preserves null measurements and encodes oversized integers
exactly. Compact indices replace only explicitly declared index fields.

For binary or ternary reverse/add, select the modular endpoint explicitly
to query the residue and physical width without rendering the integer.

```sh
number-compiler reverse-add --base 2 --seed 22 --nth-power10 80 --no-value --info arithmetic.modular --arithmetic-modular-kind endpoint --modulus 1000003 --format json
```

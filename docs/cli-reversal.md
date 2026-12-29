# Reversal commands

Choose the seed and its radix first. The physical cut fixes a finite source width.
For counts and traces, check which steps and boundary digits the query covers.

[CLI reference](cli.md) · [Exit status](cli.md#exit-status) · [Budgets](cli.md#budgets-and-proof-scope)

- [Exact rational `2rev10` seeds](#exact-rational-2rev10-seeds)
- [Finite continued fraction of the padded √8 output](#finite-continued-fraction-of-the-padded-8-output)
- [Exact nth-root `2rev10` seeds](#exact-nth-root-2rev10-seeds)
- [Five-reversal observations](#five-reversal-observations)
- [Selected reversal width and weights](#selected-reversal-width-and-weights)
- [Reversal matrices and traces](#reversal-matrices-and-traces)
- [Double-reversal observations](#double-reversal-observations)
- [Octal XOR reversal](#octal-xor-reversal)
- [Decimal reverse/add availability](#decimal-reverseadd-availability)
- [Reversal residue and carry views](#reversal-residue-and-carry-views)
- [Reverse boundary certificates](#reverse-boundary-certificates)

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
records the radix, multiplier and authenticated endpoint side. The default observation requires two ticks. Unsupported or unresolved
sources are refused.

Explicit `finite` and `marked` cuts accept any positive `--nth` within
`--max-steps` and the work and state limits. For example, to observe four
steps on the rational above, add `--continued-fraction-cut-mode finite`
and replace `--nth 2` with `--nth 4`. Each step reverses the current whole
digits and the same number of fractional positions. The whole width is
measured again after every product. The JSON field `skipped_ticks` counts
steps skipped after an exact return of the entire scaled integer. Without
such a return the work grows with the steps taken. This operation makes
no claim about an infinite reversal orbit.

Use `--continued-fraction-cut-mode finite` with an explicit physical cut to
read any nonnegative rational within budget, including zero, integers and
terminating decimals. For example, in the first command above use `--seed 1/8`
and set both digit counts to 3. At two ticks the steps give 1.042 and 4.802 in base 10.
For radix b and cut K the initial integer is floor(seed × b^K). At each step
reverse exactly K fractional digits plus the current whole digits, then multiply.
Below one the whole part occupies zero positions. Keep leading fractional zeros
and recalculate the whole width after multiplication. The packet reports
`finite_rational_radix_cut` and the exact CF of the resulting integer divided
by b^K, up to the requested depth. This mode makes no phase-limit prediction.

Use `--continued-fraction-cut-mode phase` to include the nonrepeating prefix
in a rational phase query. For example, use `--seed 1/6` in the decimal
phase command above. The physical cut must cover the nonrepeating prefix.
In this mode alone, `--continued-fraction-source-digits` can exceed the cut.
Reserve enough digits to cover both the cut and the prefix plus one full
period. A zero remainder certifies termination without another digit.
For example, `1/101` in decimal repeats `0099`. A three-digit cut with
four source digits reverses only `009` and charges all four digits to
authenticate the period. The source cap applies to the full reservation
before acquisition. For a reduced denominator q, long division has at most
q distinct remainders. The period search therefore needs at most q digits
even with a larger reservation. This bound does not shorten the physical cut.
The packet reports `preperiod`, `period_length` and the phase counted from
the end of that prefix. A terminating expansion continues with repeating
zero. The first result may have zero whole digits if its width has settled.
The reader keeps the endpoint side and returns only coefficients common to
the finite cut and its phase bracket. For example, a closed bracket
[24, 24.3] certifies 24. A second coefficient is uncertain because the
expansion can end at 24. A bracket [23.9, 24] has no common first coefficient.
Use `finite` for an unsettled width.

A nonsquare positive integer root, such as `--seed 'sqrt(2)'`, is also
accepted for an explicit finite cut. Its radix digits are certified before
reversal, and the source and first-result markers are fixed for that cut. The
`finite_quadratic_radix_cut` packet identifies this exact finite operation;
it does not infer an infinite backward stream or an irrational reversal limit.
An exact integer remainder supplies the last CF coefficient. Requests beyond
that point return the finite expansion with `complete: false` and exit 3.

Use `--continued-fraction-cut-mode marked` for `pi`, `e`, their nonnegative
integer offsets (such as `120+pi`), `phi`, or `root(k,P/Q)` for a nonnegative
rational and degree 1 through 64. The spelling `sqrt(1/2)` means `root(2,1/2)`.
The reader certifies the initial floor at the requested cut and applies the
same fixed-scale steps as for finite rationals. For example, in radix 10
with multiplier 3 and a two-digit cut, `root(3,2)` starts at 1.25. The first
two results are 15.63 and 109.53, giving initial coefficients 109 and 1.
The `finite_real_radix_cut` packet allows zero whole positions at either
step. Changing the cut can change the scale of the result.

## Exact nth-root `2rev10` seeds

Use `root(degree,radicand)` with an exact nonnegative integer or fraction.
Degrees range from 1 to 64. An irrational root supports the same even-tick
`spatial.digit-band` query as `sqrt(2)`. A perfect rational root uses the
rational value route, so `--seed 'root(3,1/8)' --nth 2` returns `1/5`.
The API offers `root_double_reverse_band` for irrational roots and
`nth_root_double_reverse` for rational perfect roots. Precision and work
limits can refuse a request. No period claim follows from a digit window.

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

## Octal XOR reversal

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

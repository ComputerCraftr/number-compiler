# Comma source-cycle release and indexed admission

Period: 2026-11-29 through 2026-12-05 (Sunday–Saturday).

[Week index](README.md)

## Objective

The November 29–30 work put the checked source-cycle writer behind the
installed A367620 command, separated bounded decade proofs from the release
graph, and reduced certificate admission work in fresh processes.

## Changes

The production switch landed at `5c52875a`. The source-20 proof certifies the
first surviving root, the unique infinite continuation, ordered forks and
exact writer queries. The ownership change separated the source cycle,
shared proofs and bounded decade regressions. Both bounded roots remain
registered. [Comma research](../../research/comma.md) · [Release theory](../../../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy)

Commits `dc3322cd` through `031f1a17` added a versioned navigation index
derived from the byte-identical v4 export. The term's source store authenticates
each requested byte range before decoding it. Decoded actions are charged to
their owner. A second owner may reuse authenticated bytes subject to the file
revision and cache-generation checks.

## November 30 installed admission comparison

Linux x86-64, seven fresh installed console processes per wheel and index.
Both wheels returned the same outputs before and after. Timings are medians in
milliseconds and include interpreter startup.

| A367620 index | Exact term | Native before → after | Pure before → after | Decoded action rounds |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 20 | 560 → 154 | 560 → 151 | 0 |
| 20,000 | 1039404 | 559 → 154 | 560 → 150 | 2 |
| 412,987,860 | 19999999999 | 561 → 155 | 556 → 153 | 6 |

The first query decoded the prefix block alone. In a separate repeated
query on the same installed lease, writer medians ranged from 7 to 138 µs
across the two wheels and three indices. Those measurements use already
admitted blocks and exclude process startup and fresh admission.

## Established results

The registered release, native export and installed gate passed after proof
relocation. Both `Comma_Bounded_Decade_Regression` and
`Comma_Bounded_Decade_Regression_Level2` passed their registered builds.
[Bounded session registrations](../../../proofs/isabelle/families/comma/bounded_decade/ROOT)

The indexed path passed old-path parity, tight-budget and cache-generation
controls, including revocation of an open digit stream. An invalid index or
demanded block fails closed. An untouched block is left undecoded.

## Rejected approaches

The eager decoder remains a release verification reference. Reading and
validating every JSON round for a point query accounted for most of the
cold admission cost. The navigation index cannot authorize new source data
or extend the theorem's query scope.

## Validation provenance

The relocation proof gate ran at `2b623a92`. The cold comparison used
`bca7999b` and fresh wheels from `fc908d0c`. The final
`031f1a17` follow-up kept wheel sources unchanged. On that source,
89 targeted guarded tests passed. Both wheels passed installed entry point,
reference prefix, deep-fork, clock and invalid-artifact checks. The proof-index
audit passed. An export from the retained kernel-checked heap regenerated the
shipped index byte for byte.

## November 30 public Comma commands and fork choices

`comma` is the public term command and A367620 keeps its case-insensitive
alias, existing options and serialized ID. The checked term at index
412987859 is still the fork value `19999999918`, and index 412987860 is
its surviving child. The published index discrepancy remains documented
with the exact query proof.
[Term-index comparison](../../research/comma.md#first-fork-index-discrepancy)

`comma-branches` and A400003 count forks from 1. The proof-bound cycle
origin selects the smaller child at the first fork. The ordered cycle rows
supply the remaining choices, with the closing selection aligned to the
first decision. The results at forks 1, 2, 314, 315 and 316 are 0, 0, 1,
0 and 0. A cold request read the 63,274-byte authenticated directory and
the 22,956-byte cycle block. It decoded zero prefix or round blocks and
issued no term writer or output stream.

The current [A400003 b-file](https://oeis.org/A400003/b400003.txt) supplies
all 314 one-based rows under the repository's separate OEIS fixture license.
The SHA-256 is
`121d37422c55ec7101b786e543e49eace049d6b9f0fe46e992d6c01cb0179cab`.
[OEIS fixture attribution](../../../tests/support/oeis/README.md)

Fresh native and pure Linux x86-64 wheels from `1a5bee19` passed the
package and installed export checks. The guarded Comma, CLI, docs and
installed selection passed 1,540 tests in 169.69 s of guarded wall time.
Its wheel controls covered all 314 rows, wrap, (10^{100}+23), text and
JSON, help and list, budget refusal, and mutations to the index and cycle
block. The proof index passed and a re-export from the retained
kernel-checked Isabelle heap reproduced the packaged v4 bytes and index.
The line cap, ownership, recursion and clone checks also passed.
This verification reused the checked heap. The branch feature changes no
Isabelle source.

## November 30 source-owned decimal words

The indexed writer issues a signed collar or a fixed-leading Entry cut
before it constructs the requested endpoint. The collar handles
borrowing, stripped leading zeros, seams, and direct decimal run
emission. The term owner retains up to 32 demanded affine words as
64-bit packed digits. A cache hit stays within the same revocable
source lease. Other bases and mixed full renders keep exact scalar
conversion.
[Decimal readout scope](../../research/comma.md#decimal-digits-from-a-checked-cut)

The opt-in factored locator folds the authenticated entry clock through
the first phase wrap. At exponent 929 its denominator occupies 934
decimal digits. An exact integer query supplies one word's high band
and signed low carry; small cuts use the collapsed divide, and deeper
cuts evaluate the remainder gate. Seven installed integer cases,
including both 120-copy motifs and the 256-block Cartier fixture,
each measured one rational admission, four compact reads, five gated
words and one retained word hit. These cases issued no endpoint
or threshold comparison. The separate installed equality control
requested one comparison to return 4. Tests also checked lower
and upper Entry refusal and cache revocation.

Fresh pure and native Linux x86-64 wheels compared `e536c76a` with
`5e6e36c7`. The baseline band used the already available scalar owner
and one division and residue extraction. Cold API samples include
creation and authenticated source selection.

| Demand | Pure before → after | Native wheel before → after |
| --- | ---: | ---: |
| Cold signed collar band, ms | 204.47 → 196.51 | 205.15 → 195.24 |
| Warm signed collar band, µs | 21.73 → 11.06 | 21.88 → 10.55 |
| Cold mixed band, ms | 205.90 → 191.99 | 204.59 → 191.23 |
| Warm mixed band, µs | 21.07 → 15.18 | 21.10 → 14.94 |
| Cold signed decimal CLI, ms | 494.07 → 472.31 | 465.32 → 455.15 |

The factored mixed case cost 212.11 ms cold on the pure wheel and
205.64 ms on the native wheel, against 198.57 and 196.55 ms for the
ordinary affine readout. The warm cached word took about 14 µs on
both wheels. A new native-wheel cut took about 94 µs with the factored
option and 51 µs with the ordinary affine path. A refused factored
native-wheel request took 269.59 ms against 192.34 ms with the
option disabled. The modular powers in the instrumented first mixed
request took 3.86 µs for the guard and 2.50 µs for the word. The retained
word hit issued neither. These results keep the factored path opt-in.

The 128 guarded targeted checks, both wheel package verifications and
52 guarded documentation and policy checks passed.
The proof-index audit passed and a guarded export from the retained
checked heap matched the packaged v4 artifact. The optional cold
rebuild was stopped while compiling the writer heaps. This tranche
changes runtime consumers and leaves the registered theories intact.


## November 30 SIMD words and repeated Entry cuts

The native receiver executes SSE2 on the Linux x86-64 wheel. It packs one
16-digit word before endpoint construction and reuses that word for point,
band, stream and render reads. The acceptance checks exercised real mixed
Cartier terms, signed seams, zero and nine runs, clipped words, scratch
refusal, and lease revocation. They forbid endpoint and child evaluation on
the admitted queries. The pure wheel uses the exact scalar receiver.

The checked later-wrap Entry is reached at exponent `929 + 924*k`. The
ordered-cycle and crossing-prefix proofs establish its unique first hit on
the source-20 stream. The Entry theorem certifies the guarded physical cut,
and its receipt names the exact v4 export digest. Relative cuts cancel the
common origin, so the query does not evaluate the absolute elapsed clock.
The installed cases cover wrap one, a genuinely compressed wrap count
`10^100`, signed low and high seams, and out-of-Entry refusal.
[Registered Entry release](../../../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy)

Matched installed medians on `3284e2a6`, including admission for every cold
API request and process startup for each CLI render. The earlier compact
receiver in this tranche folded the ordered cycle before reading the word.

| Compact demand | Native wheel before → after | Pure wheel before → after |
| --- | ---: | ---: |
| Cold first Entry band, ms | 209.12 → 2.50 | 209.34 → 2.45 |
| Cold later Entry, three bands, ms | 217.02 → 2.61 | 220.18 → 2.57 |
| Later Entry decimal CLI render, ms | 497.33 → 199.20 | 495.93 → 178.98 |
| Later Entry, fresh owner with warm process cache, ms | 0.64 → 2.94 | 0.60 → 2.89 |

Cold admission reads 25,341 action-block bytes and the 379-byte proof receipt.
It decodes five rounds where the previous receiver decoded 1,238. The warm
process cache reuses all six authenticated block payloads and still parses
the five demanded rounds. Repeated reads on one owner retain its words.

On the native wheel, with otherwise identical requests, the fresh mixed
word measured 49.95 µs scalar and 41.06 µs SSE2. A retained aligned mixed
word measured 7.68 and 6.49 µs. All 101 repeated native requests hit the
same tile. The unaligned compact band measured about 23.4 µs SSE2 and
11.2 µs on the pure receiver. Ordinary cold CLI renders showed no repeatable
native win. SIMD remains opt-in. The old absolute first-wrap rational
option also remains opt-in. An out-of-window literal request measured
276 ms with that option and 194 ms on the ordinary native-wheel path.

The December 1 recheck at `e78e7db9` passed 66 guarded targeted tests, four
selected Comma P0 tests, 53 repository and documentation tests, and both wheel
package gates. It repeated the later Entry cold API median at 2.63 ms on both
wheels and the CLI render at 183.84 ms native and 178.10 ms pure. Linux x86-64
exercised SSE2 and the pure fallback. ARM64 was outside the installed
validation. The audited kernel build took 46.55 seconds under the 60-second
guard, reusing the retained checked v4 heap. Both exports matched the packaged
bytes. The interrupted cold writer rebuild is preserved as historical
evidence.

## December 1 signed packed-band reuse

A compressed Entry now issues one ordered decimal action under its existing
source lease. The bounded low edge determines the carry into the gap. The
same zero-input action transports that carry through each position in the
gap, and the high edge receives its outlet. The action supplies point, band,
stream and render output without opening individual decimal words. An
authenticated wrap-one example reused one action across 55 distinct all-nine
words and both bounded seams. Changing the source, phase, width or collar
refuses the retained action. Scratch-allocation refusal retains the exact
word path. [Packed-band theorem](../../../proofs/isabelle/families/comma/source_cycle/writer/comma_packed_entry_band/Comma_Packed_Entry_Band.thy)

The new session checked Euclidean composition, the closed return's fixed
carry after at most two passes, and the exact sparse output on the guarded
source-20 Entry. The radix-10000 control with multiplier 46 produces four
all-nine lanes at carry 45 and four zero lanes at carry 46. The scratch run
matched 193,694 tile controls, 5,000 synthetic motif comparisons, and 116
words from real rational sources. The real repeated borrow is a uniform
run. General mixed motifs still require an authenticated repeated source.
The scratch fused SSE2 leaf measured 23.6 ns per tile versus 17.4 for scalar
lanes and 14.1 for scalar wide arithmetic, and remains disabled.

For the opt-in integer rational locator, the scalar path can evaluate one
requested band of 17–64 digits with one signed inlet calculation. Each
request uses the existing remainder gate. The native mode retains its
existing cached words for this literal path. An initial native-wide trial
regressed warm reads, which is why the wider rational read is enabled only
on the scalar route.

Matched Linux x86-64 medians compare runtime-identical starting-main wheels
at `a49171e0` with fresh wheels at `9a089be4`. Cold API measurements include
source admission. Retained measurements reuse the same owner.

| Request | Pure before → after | Native before → after |
| --- | ---: | ---: |
| Three 64-digit seam bands, cold API, ms | 2.64 → 2.46 | 2.92 → 2.48 |
| Three 64-digit seam bands, retained, µs | 259.7 → 88.4 | 81.8 → 86.8 |
| Three distinct digits, retained, µs | 131.7 → 36.2 | 64.7 → 36.8 |
| Decimal render, retained, µs | 1516.6 → 39.6 | 2682.3 → 40.3 |
| Mixed rational bands, retained, µs | 547.0 → 233.1 | 65.0 → 68.0 |
| Compressed outside-Entry refusal, µs | 207.2 → 208.2 | 208.7 → 209.1 |
| Compressed decimal CLI render, ms | 180.1 → 179.0 | 185.6 → 181.9 |

Cold pure point requests varied between runs, and the end-to-end CLI samples
showed no stable speedup. The installed controls forbid child traversal,
endpoint construction and legacy word evaluation on admitted sparse
requests. The wider scalar mixed controls use one inlet action per requested
band and retain the exact locator seam test.

The scoped kernel check took 29.13 seconds using the retained source-cycle
and Entry heaps. Both fresh wheels passed their package and export checks.
The guarded selections passed 54 targeted tests, four selected Comma P0
tests, and 53 repository and documentation tests. Linux x86-64 covered the
native dispatch and pure scalar path.

## December 1 mixed rational aperture

The opt-in first-wrap path now checks a normalized 64-digit source aperture
for four identical 16-digit words before evaluating individual words. The
signed multiplier carry and the subtraction borrow are bound separately.
The checked return allows distinct positions inside that aperture to reuse
one packed action. A changed source word takes the exact fallback.
Implementation `860fba54` and installed lease control `679733ef` cover
distinct reads and revocation. General mixed repetition and later absolute
indices remain outside this admission.
[Exact normalization and carry proof](../../../proofs/isabelle/families/comma/source_cycle/writer/comma_mixed_rational_band/Comma_Mixed_Rational_Band.thy) · [Installed comparisons and dispatch scope](native-performance.md#december-1-guarded-whole-tile-and-whole-band-dispatch)

## Remaining work

Relative Entry addresses cover the fixed `1/0/3` chart at its certified wraps.
Other charts and arbitrary compressed absolute indices have no such receipt.
The old integer locator keeps the exact fallback. Its concrete affine
elapsed-clock coefficients across the rotated 314-row cycle have runtime
parity checks and a separate checked sector-duration identity. Their equality
to the kernel's full elapsed fold remains open.

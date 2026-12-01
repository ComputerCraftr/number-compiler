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
shipped index byte for byte. Local receipts are under
`ownership-reorganization-20261130` and `comma-indexed-admission-20261130`.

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
Isabelle source. Local receipts are under `comma-branches-20261130`.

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
Local receipts are under `comma-decimal-readout-20261130`.

## Remaining work

The indexed tranche stopped a detached cold rebuild after it started
rebuilding the 181-session inventory. Its proof binding was checked by
re-export from the previously checked heap. A fresh full release build on the
indexed revision was outside that verification.

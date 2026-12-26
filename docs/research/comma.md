# Decimal Comma terms and forks

<a id="decimal-comma-cylinders-and-a367620"></a>
<a id="decimal-comma-sequence-and-a367620"></a>

## The operation and current result

A comma step joins the last digit of the current number to the first digit of
the next number, then adds that two-digit increment. For example, `20 → 22`
adds `02`, and `22 → 46` adds `24`. A candidate is valid when its computed
first digit matches the digit used in the increment.

Sometimes two next numbers pass that test. This is a fork. The route that
can keep going forever from 20 is unique. `comma` reads the numbers on that
route, and `comma-branches` reports which child it takes at each fork.
[Fork decisions](#fork-decisions)

## Reading guide

- Use [the decimal rule](#arithmetic-and-admission) to calculate the possible
  next terms.
- Read [the global stream and writer](#certificates-and-proof-scope) for the
  source-cycle result, ordered forks, and weighted prefix queries.
- [Decimal digits from a checked cut](#decimal-digits-from-a-checked-cut)
  explains how a band can read a run of digits before the term is built.
- See [the sector arithmetic](#carry-normalization-and-source-action-authority),
  and [bounded decade regression](#bounded-decade-regression) for the local
  arithmetic and the scope of the finite checks.
- The [fork decisions](#fork-decisions) explain the binary sequence A400003.
- The [first-fork index discrepancy](#first-fork-index-discrepancy) records a
  difference from the published anchor.

## Arithmetic and admission

Write the current number as `k = 10m+d`, where `d` is its last digit. For each
possible next first digit `e` from 1 through 9, compute

\[
k' = k + 10d + e.
\]

Keep a candidate exactly when its first decimal digit is `e`. The ordered set
of candidates is the current number's children. A number can have no children,
one child, or two children. At a fork the release checks which child has an
infinite continuation.

The [independent OEIS extract](../../tests/support/oeis/b367620.txt) begins
`20, 22, 46, 107, 178, 260`. Its indices start at 1. The
[child arithmetic](../../src/number_compiler/sequences/comma/arithmetic.py)
preserves the decimal candidate rule at small values and at sector boundaries.

## Certificates and proof scope

The registered [`Comma_Source_Cycle_Release` theory](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy) contains
`comma_source_cycle_release_checked`. This theorem combines global root safety,
uniqueness from 20, ordered source-cycle programs, exact elapsed-step
equations, and the export contract. Among the listed decimal roots, 20 is the
only root with an unbounded path. Every positive source with such a path is at
least 20.

The export contains the checked cycle and source-20 prelude needed to answer
queries. The compiled writer covers 314 cycle points with 1,238 checked round
programs. Each admitted program keeps ordered children and exact elapsed steps.
The packaged artifact is tied to the theorem through the release registry.
On a cold query the installed writer authenticates a versioned directory and
reads only the pieces the cut uses. A source owner retains decoded rounds for
later cuts. The release gate regenerates the directory from the checked native
export.
See the [writer theorem](../../proofs/isabelle/families/comma/source_cycle/writer/comma_source_cycle_compiled_writer/Comma_Source_Cycle_Compiled_Writer.thy),
[export contract](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_export_contract/Comma_Source_Cycle_Export_Contract.thy),
and [production admission](../../src/number_compiler/sequences/comma/source_cycle_store.py).

The weighted prefix consumer locates a requested sequence index by combining
completed round weights and then selects the exact position within the
remaining admitted program. Its returned term index counts physical comma
steps. Phase, source coordinates, and ordered fork alternatives keep their
own roles in the checked contract. The
[installed controls](../../tests/validation/runtime/comma_source_cycle_installed_fixture.py)
cover the first term, both sides of deep forks, and first-stop outputs.

## Carry normalization and source-action authority

<a id="two-digit-carry-generator"></a>
<a id="normalized-interior-cycle-return"></a>

The same decimal rule can be expressed by its last digit and remaining prefix.
If `k=10m+d` and the selected child's first digit is `e`, then

\[
d'=(d+e)\bmod 10,\qquad
m'=m+d+\left\lfloor(d+e)/10\right\rfloor.
\]

This separates the last-digit update from its carry into the remaining
prefix. For a fixed leading digit `f`, put `g=gcd(f,10)`,
`L=10/g`, and `r=d mod g`. One complete phase cycle has displacement

\[
P=10\bigl(Lr+gL(L-1)/2\bigr)+Lf.
\]

When every intermediate value stays in the admitted sector, `t` complete
cycles represent `tL` physical steps and add `tP`. The sector guard checks
the intermediate prefixes before crossing a power-of-ten boundary. The
[normalized cycle theorem](../../proofs/isabelle/families/comma/audit/comma_interior_cache/Comma_Normalized_Cycle.thy)
gives the exact displacement, duration, and boundary guard for repeated
cycles. The occurrence's actual width and elapsed count remain part of the
query result.

### Punctured decimal ports

For `f,d` in `1..9`, a decimal border can be represented by the ordered
pair `(f,d)`. The checked
[root-pair theorem](../../proofs/isabelle/families/comma/shared/arithmetic/comma_vieta_root/Comma_Root_Pair_Port.thy)
connects its crossing calculations to ordered roots under the stated source and
guard premises. These local calculations are ingredients for an admitted
physical path. The global stream and writer obtain their authority from the
source-cycle release.

## Decimal digits from a checked cut

For example, `2 × 10^5 − 18` is `199982`. The borrow changes the
leading 2 to 1, leaves a run of nines, and puts `82` at the units end.
The source-cycle writer can issue that kind of signed decimal expression
before constructing the integer. A digit, band, or stream can read the
two edges and the intervening run directly. A decimal render can emit
the run in one byte operation. Mixed Entry offsets can issue individual
16-digit words using the fixed-leading affine action. A repeated word
read uses the retained, source-bound packed word.

At the first complete phase wrap, the authenticated clock can also
issue the Entry index as `I = (a × 10^p + f)/d` with `p = 929`. Let
`t = n − I`, let `L` be the complete-period length, and let `M` be
its displacement per tick. The exact Entry guard is
`M*t + M*((-t)%L) + u + H <= 10^p`, where `u` is the Entry offset
and `H` its checked headroom. The comparison can be made without
assembling `I` or `t`. A single requested decimal word combines the
index cut, the modular phase of the factored locator, and the signed
carry. The larger cut asks for a discarded product remainder only
when it can change the carry.

The first-wrap absolute-index readout remains opt-in. The source owner can
also issue an index as an offset from the same authenticated Entry at a later
wrap. A request such as `--entry-cut 1,7,900,-41` selects an offset
`7*10^900-41` from wrap one. The common origin cancels before evaluating
the word, so admission reads five authenticated round blocks and leaves the
absolute elapsed clock unevaluated. The checked Entry release proves that
the unique source-20 stream reaches the same Entry chart every 924 decade
crossings. It proves the first hit and exact offset law for the guarded
physical prefix, including `L=10`, `M=46`, `u=3` and `H=177` for this chart.
The four-component form covers sparse offsets with a bounded coefficient
and signed collar. The absolute-index path retains its gated carry test.
Ordinary integer queries still handle Near and germ cuts outside this guard.
[Checked Entry release](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy)

A sparse Entry can pack its bounded edges for reuse across distinct cuts.
For example, subtracting 1858 below `322*10^900` changes the high edge to
321 and leaves a span of nines. The low edge fixes the incoming carry at
−1. At each blank position the same zero-input action emits a nine and
passes −1 to its successor. In a more general band, a carry can stabilize
after at most two passes when the same source action repeats and preserves
the bounded carry interval. The checked sparse representation supplies
that repetition for its uniform spans.
[Signed packed-band proof](../../proofs/isabelle/families/comma/source_cycle/writer/comma_packed_entry_band/Comma_Packed_Entry_Band.thy)

The first-wrap rational source also checks a bounded, aligned mixed
aperture. It cuts 64 digits of the normalized input offset and tests
whether they consist of four identical 16-digit words. It derives the
signed multiplier inlet separately from the subtraction borrow. The
inlet, first two words and settled carry determine the whole aperture,
including the next carry. Requests at different positions inside the
aperture can reuse it. A changed input word takes the usual exact route.
[Normalized input and signed return theorems](../../proofs/isabelle/families/comma/source_cycle/writer/comma_mixed_rational_band/Comma_Mixed_Rational_Band.thy)

The optional native receiver packs each eligible 16-digit word using the
platform's SIMD instructions and shares the retained word between bands,
digit reads, streams, and decimal rendering. The scalar receiver admits
the same compact Entry addresses.
[Registered release theorem](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy) ·
[Compact CLI contract](../cli.md#compressed-entry-cuts) ·
[Installed rational controls](../../tests/validation/runtime/test_installed_comma_rational_readout.py).

## Bounded decade regression

The separate
[`Comma_Bounded_Decade_Regression` fixture](../../proofs/isabelle/families/comma/bounded_decade/receipts/comma_bounded_decade_regression/Comma_Bounded_Decade_Regression.thy)
retains the checked seed and level 0/1 rows across 46 phase-equivalent
representatives. Its first-stop lemma checks the reported stop position and
terminal against the corresponding source prefix. The
[level 2 lookup fixture](../../proofs/isabelle/families/comma/bounded_decade/joins/comma_bounded_decade_regression_level2/Comma_Bounded_Decade_Regression_Level2.thy)
checks 46 previously issued receiver lookups. These are bounded regression
receipts with their stated premises. The global release is established by the
source-cycle theorem above.

### Earlier boundary and quotient experiments

Use these links for the earlier work behind the checked source-cycle approach.

- <a id="boundary-quotient-and-weighted-returns"></a>Group boundary states and
  track how many steps a return takes. [Boundary quotient](../sprints/week-of-2026-09-20/comma.md#comma-boundary-quotient)
- <a id="exact-exponent-transport-across-decade-re-entry"></a>Carry a boundary
  description across powers of ten. [Powered decade layers](../sprints/week-of-2026-09-27/comma.md#powered-comma-decade-layers)
- <a id="ordered-future-control-congruence"></a><a id="executable-future-observer-audit"></a>
  Check which observations preserve later decisions.
  [Future quotients and phase reuse](../sprints/week-of-2026-09-27/comma.md#september-30--executable-future-quotients-and-phase-reuse)
- <a id="sibling-borrow-and-survivor-observation"></a>Follow the surviving
  child under the checked branch rule. [Survivor induction](../sprints/week-of-2026-09-27/comma.md#september-30--survivor-induction-and-quotient-proof-reuse)
- <a id="packed-temporal-control-candidate"></a>Encode candidate transition
  rules in a small table. [Packed temporal control](../sprints/week-of-2026-09-27/comma.md#comma-packed-temporal-control)
- <a id="first-crossing-global-root-reduction"></a>Reduce the initial root
  question to its first boundary. [Global root entry reduction](../sprints/week-of-2026-09-27/comma.md#september-30--global-root-entry-reduction-and-forest-cutover-audit)

[Curated derivations and counterexamples](../archive/research/superseded-approaches.md#comma-boundary-quotients) ·
[Cutover history](../sprints/week-of-2026-11-01/comma-global-cutover.md)

## Fork decisions

When a term has two children, `comma-branches` reports which child continues
along the infinite source-20 path. It returns 0 for the smaller child and 1
for the larger child. The first fork is at the value `19999999918`. Its
surviving child `19999999999` is the smaller of the two, so the first fork
has index 1 and value 0. The sequence is published as A400003. A399179 was its
previous identifier. [First-fork theorem](../../proofs/isabelle/families/comma/source_cycle/source/comma_source20_query_contract/Comma_Source20_Query_Contract.thy) · [OEIS sequence](https://oeis.org/A400003) · [OEIS renumbering notice](https://oeis.org/wiki/Deleted_sequences)

The checked entry leads into the ordered 314-row source cycle. A row's
selected `N` side corresponds to the smaller child and `Z` to the larger
child. The first cycle row gives the decision at fork 2. Its last row
selects `N`, matching the initial fork when the period wraps. A branch
query authenticates the source-cycle data and selects by residue modulo
314. The modulus is in fork units. The term writer has a separate weighted
clock for every comma step.

## First-fork index discrepancy

The published first-fork value is `19999999918`, with ordered children
`19999999999` and `20000000000`. The paper and OEIS identify the fork at
index **412987860**. The source-20 proof and an independent literal counter
starting at `k=20, n=1` place it at index **412987859**, after 412,987,858
transitions. The checked release places the surviving child `19999999999` at
index **412987860**.

The [source-20 proof](../../proofs/isabelle/families/comma/source_cycle/source/comma_source20_symbolic_unique/Comma_Source20_Symbolic_Unique.thy)
and the release theorem state the finite prefix and query equations. The independent
[installed controls](../../tests/validation/runtime/comma_source_cycle_installed_fixture.py)
exercise the fork and its neighbors. The earlier
[reproduction record](../sprints/week-of-2026-09-20/comma.md#a367620-integration)
retains the literal-counter details. The two sets of term indices identify
the same physical fork and agree on its choice in A400003.

## Source quotient and the historical future proposal

The physical source issues shifted-clock N and Z children in order. Its
finite refinement stabilizes, and the resulting source quotient preserves the
label, ordered children and all-branch termination (`766d7a1db`,
`5b7c39aea`, `6f85a8629`, `9987a7e17`). The projected control may merge
source classes: it does not retain the full height. The source-derived least
losing depth agrees with the physical depth; a fork has depth one plus the
maximum of two finite child depths, and no finite depth if either child is
unbounded (`f49189cac`). Finite-depth states have only finite-depth children,
while a live fork has at least one live child (`3f535bd32`).

A checked semantic summary gives the physical fork trace (`c9941c7d6`).
The trace identifies a common parent and both ordered child markers.
At the shifted phase, the marker represents an unbounded literal path
exactly when the child's branches do not all terminate. Marker uniqueness
(`36fd86460`) therefore gives exactly one nonterminating child at every
valid nonterminating fork (`e2c457bde`). Both children can terminate at
a finite fork. Neither conclusion requires a numerical rank.

The old M204 developer tables were removed at `5490a9604`. The historical
fingerprint was retired at `d965f9ff6`, followed by the v3 parser, rank
payload and rank audit at `3b1d7745e`. The maintained offline comparison
reconstructs
14,784 source states and 4,716 classes, checking control, live/dead membership
and both ordered edges up to a bijection of local class identifiers. This
comparison alone cannot authorize a runtime selector. The physical
least-depth theorem above remains distinct from that rank-free comparison.
The 314 physical cycle traces and `round_witness.ML` remain separate. Indexed
head binding still needs the source, output and both ordered ports. The swap
control for canonical keys 39 and 628 is rejected (`fb6852626`). Historical
class 3 and canonical key 628 have matching diagnostic signatures but their
numbering is local to each graph. The historical proposal selected class 1 at
North/2 phases 923 and 503, while the canonical crossings have heights 1 and
2. A source-to-historical correspondence would therefore be many-to-one and
must preserve phase, observed control, liveness and ordered slots. Recovering
full height from a historical ID is not required.

The release cycle issuer checks 314 point traces and their adjacent steps
across 15 batches, accounting for 924 crossings. Its 140 runs and 139 shift
witnesses in the separate Moore audit serve a different minimality check.
These counts describe proof work, not an independently certified symbolic
replacement.

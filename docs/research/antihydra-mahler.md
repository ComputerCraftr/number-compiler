# Antihydra arithmetic, literal machine, and Mahler action

## The operations

The Antihydra arithmetic starts at 8 and repeatedly adds half the current
value, rounding down. Its first values are `8 → 12 → 18 → 27`. A separate
ledger starts at zero, gains two when the old value is even, and loses one
when it is odd. The associated literal machine moves a head over a tape.

Mahler's question repeatedly multiplies a real number by (3/2) and asks
whether its fractional part always stays below one half. For example, 7
becomes 10.5 on the first multiplication, so it fails that strict condition.

## A conditional result for Z-safe orbits

Suppose a real number that stays safe forever lines up with the machine at a
point it actually reaches. Then the machine eventually runs out of balance
and stops. The proof needs that meeting point. Every number in `[7, 7.5)`
fails the fractional test within two steps, while the source-seven ledger
is still nonnegative. A later meeting point is open, as are standard
blank-start halting and the existence of a Z-number.
[Separation theorem](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Safety_Ledger_Separation.thy)

In the theorem, `D = H - 1` is the centered arithmetic state and
`y = D + t` is the real orbit at that state, with `0 ≤ t < 1/2`. Z-safety
requires the fractional part of `y(3/2)^n` to stay below `1/2` at every
nonnegative tick. For any finite starting balance, the ledger eventually
goes negative if this aligned tail stays safe. Isabelle's
`safe_prefix_source_bounds` proves the
integer-part alignment for each safe prefix, and
`antihydra_family_centered_orbit` connects that centered orbit to `H - 1`.
Isabelle proves the first negative ledger entry in
`mahler_z_safe_first_negative_ledger`. The same theory's
`antihydra_z_safe_later_join_first_failure` uses the actual balance remaining
at a safe arithmetic prefix and identifies the first negative entry on the
original arithmetic sequence indexed from startup.
[Conditional theorems](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Conditional_Halt.thy) ·
[Integer-part alignment](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Safety_Cylinders.thy) ·
[Centered Antihydra orbit](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Family_Iteration.thy)

At a live return, such a join would make the machine halt. Isabelle's
`antihydra_z_safe_live_join_terminal_shape` uses the actual remaining ledger
at the reachable tape section. It connects the first negative arithmetic entry
to the first literal F/0 and gives the head, marked cells, and both clocks.
Recording the halt leaves those fields at the boundary.
[Conditional literal halt](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Literal_Halt.thy)

## Reading guide

- Start with the [arithmetic and ledger example](#arithmetic-and-ledger-example)
  and the [prime-bucket example](#how-prime-buckets-group-residues).
- [The compact machine and physical receipt](#the-compact-machine-and-physical-receipt)
  shows how to read a state, head position and tape from the checked result.
- For the conditional theorem's premises and the relation to finite
  cylinders, read [all-shift fractional intervals](#all-shift-fractional-intervals).
- For derivations and checked source transport, follow
  [checked arithmetic and cylinders](#checked-arithmetic-and-cylinders) and
  [source transport](#source-transport). The
  [proof index](../proofs.md#mahler-safety-and-the-antihydra-ledger) lists
  the registered theories.
- For the current machine and implementation questions, read
  [literal and barrier boundary](#literal-and-barrier-boundary) and
  [production boundary](#production-boundary). The
  [release gates](../release-status.md) track validation.

## Arithmetic and ledger example

The balance reaches six at `H = 27`. The next update spends one because
27 is odd.

| Arithmetic index | CLI value `H` | Ledger |
| --- | ---: | ---: |
| 0 | 8 | 0 |
| 1 | 12 | 2 |
| 2 | 18 | 4 |
| 3 | 27 | 6 |
| 4 | 40 | 5 |

The right mark run on a two-run tape section has length `b = H - 4`.
The blank machine takes eleven steps to reach the startup section with
`b = 4` and an empty left run. Measuring growth relative to startup gives
`x = H - 8`. It starts at zero and updates to `floor(3x/2) + 4`.
The centered Mahler value `D = H - 1` starts at seven.
[CLI contract](../cli-antihydra.md#antihydra-arithmetic-and-physical-observations) ·
[Startup proof](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Macro_Grammar.thy)

The arithmetic recurrence continues as a total sequence. The literal
machine has a first-failure boundary at the undefined F/0 instruction.
Finite arithmetic composition and minimum-prefix ledger guards have checked
source-bound laws.

## The compact machine and physical receipt

The compact code is
`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`. Each underscore
separates one state row, from A through F. The two entries in a row
are for reading 0 and 1. For example, at the blank start, `1RB`
writes a 1 at cell 0, moves right to cell 1, and enters state B.
`---` at F/0 ends the run with the head and tape at that boundary,
and adds no physical move.

The binary first-visit tree normal form fixes blank as 0 and the
first written nonblank symbol as 1. The first move points right.
States receive their letters in first-visit order. The checked trace
first visits A, B, C, D, E, and F at physical ticks 0, 1, 2, 4, 7,
and 12. This determines the naming and orientation under state
relabelling and reflection of the tape.
[Machine encoding and normal form](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Machine_Encoding.thy) ·
[Blank-start enumeration conventions](https://bbchallenge.org/method)

At the third return the head reads a blank in state E at cell 17.
The marks occupy cells `-13` through `-8` and `-6` through `16`.
The blank cell at `-7` separates the runs. The left run has length six,
which is the remaining ledger, and the right run has length 23, so
`H = 23 + 4 = 27`. The receipt binds those fields and the 419 physical
ticks to the blank-start machine. The possible later all-future Z-safe
join remains a separate conditional result.
[Checked finite receipt](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Release.thy)

## How prime buckets group residues

An observer can sort numbers by the remainder of a numerator when divided by
a prime. For example, if the dyadic denominator is fixed, numerators `3`
and `8` both have remainder `3` modulo `5`, so they start in the same
remainder bin. This makes a small part of a large arithmetic state easier to
compare.

The useful question is whether two numbers in the same bucket keep giving
the same answers after later steps. This can already fail at the next step.
[Successor counterexample](#recovered-bounded-tree-choice-observer) ·
[Exact prime and carry updates](#conditional-prime-and-carry-observations)

## One scheduler for arithmetic and finite Mahler safety

**Implemented:** [Mahler actions](../../src/number_compiler/sequences/antihydra/mahler_action.py)
are lazy projections of the same authenticated arithmetic image used by value
and ledger queries. The skew and pinned centered `11` prefix determine the
finite cap law. Source, action, extent, law and tail-offset checks remain
required. Hensel is a separate observation; neither requests physical roofs.

The registered `mahler_boundary_vieta` gives the characteristic identity
`M² − 5M + 6I = 0` for either fixed boundary update matrix. It applies the
same selected matrix twice. Mixed source-selected actions still use their
ordered composition.

**Checked finite root chart:** with `theta=2t=r²`, the source-selected action is
`theta'=(3/2)^n theta-2C`. The root-shell lemmas in
[Mahler_Source_Event_Safety](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Source_Event_Safety.thy)
preserve chronological guards and the event interval `1 ≤ (3/2)^q theta < 3/2`.
The CLI Mahler packet exposes exact rational radicand coefficients and guards
from its admitted image. This is an observer, not a new source constructor or
an all-time safety proof. [Implementation evidence](../sprints/week-of-2026-09-20/shared.md#root-shell-and-consumer-relative-moore-integration).

Binary point requests use the shared affine point germ with its independent
blank cutoff, without materializing the arithmetic endpoint or requesting
first-failure descent. Ordinary value output requests the endpoint directly;
ledger, physical and Mahler information still consume the same admitted image
through their own safety predicates. A current-point germ is not sufficient
to replace that support or prove future safety. The
[integration record](../sprints/week-of-2026-09-20/shared.md#affine-point-germ-consumers)
separates these demand savings from unchanged cold source discovery.

Physical chronology and Mahler's centered carry `C`, source residue and
rational real guard are different observations of an admitted image. The
pinned source's Mahler margin fails at return
two, where its Antihydra ledger remains safe. These predicates are distinct.

The cold carry action retains weighted innovation `J`, physical odd-step
count, ledger delta and ordered prefix minimum. Adjacent blocks compose as
`J_AB = 3^|B| J_A + 2^|A| J_B`. Translating centered `D` to physical `H=D+1`
gives the intercept `J + 2^n - 3^n` directly. Repeated growing-coefficient
arithmetic must count intermediate operand work; measuring only final
coefficients cannot establish a construction bound. Arithmetic values alone
do not issue cache or source authority. Current scheduler admission ranges,
fallbacks and the rejected flat-scan experiment are recorded in the
[cold-scheduler integration](../sprints/week-of-2026-10-18/strict-toolchain-macro-identities.md#antihydra-and-mahler-cold-integration--2026-10-26).

Mahler's bounded source-prefix constructor uses exact valuations to select
maximal even runs and odd-to-odd event blocks. Even runs retain the guard
`[0, 2^(k-1)/3^k)` and complete min-plus action. Odd-to-odd consumers use the
same even-run constructor. Consecutive odd symbols remain separate events. This
replaces repeated action composition within a known run, without assuming
that a future parity program repeats. The downloaded mod-101 and graph/remainder
packets are separate observer proposals; they are not automatically added to
ordinary queries or substituted for the current 32-tick matrix contract.

[Mahler_Exact_Even_Event_Threshold](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Exact_Even_Event_Threshold.thy)
proves chronological carry composition, the centered-to-physical offset,
high-fiber invariance, and the exact half-open even-run guard. The integer
failure predicate is `2*num*3^k ≥ den*2^k`; equality fails the guard. The current
runtime selects runs by exact valuations, without floating logarithms.

For a complete odd return whose receiving fraction lies in the next odd
cell, the finite safety query checks the exact dyadic word, the pulled-back
intermediate cuts and a modulo-7 receiving port. The integer source issues
that port before the fractional clock selects its candidate. The quadratic
character can reject a candidate, and the exact residue comparison retains
distinctions the character can miss. A finite request can also end before a
failed next guard. In that case the safe prefix still has its exact endpoint.
[Odd-return chart, conjugacy and polynomial law](../../proofs/isabelle/integration/antihydra_mahler/return_algebra/Mahler_Odd_Return_Algebra.thy)

**Proof scope:** finite associated-action laws are checked in
[`Associated_Action_Core`](../../proofs/isabelle/integration/associated_actions/ROOT) and [`Antihydra_Mahler_Integration`](../../proofs/isabelle/integration/antihydra_mahler/ROOT). The downstream
[`Balanced_Dyadic_Integration`](../../proofs/isabelle/integration/dyadic/ROOT) connects the shared numerical worklist to actual
Antihydra source bits, finite ledger guards and Mahler's demanded coefficients;
see the [executable refinement map](../proofs/balanced-dyadic-refinement.md).
Python publication/retained-ID refinement, resource bounds and a source-global
invariant remain open. Dated validation belongs in the weekly record.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#one-scheduler-for-arithmetic-and-finite-mahler-safety).

### Joining two finite windows

Which starting integers admit at least one fractional part that stays
below one half for a fixed number of steps? The
[split-window index](../../src/number_compiler/sequences/antihydra/mahler_split_window.py)
splits the steps into two shorter words. The first word limits the
fractional input to the second. Equality at the upper limit fails.
The integer seed bound selects a circular interval of right-hand residues.
Two binary searches locate each piece, then the flat scan tests the
strict cutoff on every matching entry. For a
[count without the list](../cli-antihydra.md#counting-finite-survivors), split
each half again. The [quarter streams](../../src/number_compiler/sequences/antihydra/mahler_quarter_stream.py)
merge modular sums in increasing order by starting each row where it wraps.
The [counting join](../../src/number_compiler/sequences/antihydra/mahler_quarter_count.py)
keeps the current window and the prefix needed when it crosses zero.
Those buffers can grow with the requested range.

For example, at three steps the positive seeds below eight are 1, 4, 5
and 6. The [CLI examples](../cli-antihydra.md#finite-seeds-and-binary-carry-ports) show both queries. A Python caller can use
`MahlerJointFutureAction.split_window_index(3, 1, max_words=4)` and then
`index.seeds(3, max_candidates=8)`. Seed zero consumes a candidate slot
and is excluded from the output. Test the upper endpoint separately.
The [finite guard composition theorem](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Finite_Safety_Refinement.thy)
concerns adjacent guards. The [split-window proof](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Split_Window.thy)
covers the residue arithmetic and pruning rules. The installed tests
check the reported seeds and locate their first empty intervals separately.

### Reading a raw suffix

The [raw suffix request](../cli-antihydra.md#raw-powers-of-fifteen) keeps leading
zeros. For example, the last seven digits of 15⁷ and 15¹¹ are
`0859375` and `5859375`. Adding five to the first digit preserves its
matrix modulo five. Multiplying the strings by 15 sends different
carries out of the left edge, 1 and 8. Matrix equality alone cannot
identify the next carry.

At fixed width `w` and exponent `k ≥ w`, take out the factor `5^w`.
The remaining multiplier is `3^w · 15^(k−w)` modulo `2^w`.
The [suffix action](../../src/number_compiler/sequences/antihydra/mahler_raw_suffix.py)
checks the return of −15 at `2^(w−4)` before using the reduced phase.
The parity of `k−w` restores the sign. It multiplies the low block first
and sends its carry to the upper block before checking both outputs.
Changing the width requires a new reduction.

### Reading physical carry and borrow ports

A binary subtraction borrows from its next column when the discarded low
bits of the first operand are smaller than those of the second. The
[physical borrow theorem](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Dyadic_Borrow_Refinement.thy)
applies this rule to the raw multiplication by a power of 15 and its
floor correction. In the [issued blank result](../../src/number_compiler/sequences/antihydra/runtime.py),
`result.physical_borrow_span((9,), chunk_width=3, with_carries=True)`
also asks for each multiplier’s low three carry bits at cuts 9 and 12.
Inlets follow the requested order, followed by outlets in the same order.
The span requires a safe ledger prefix from the blank source. It supplies
neither the physical clock nor an all-future fractional witness.

## Joint future-observer experiment

### Recursive source pullback and coupled boundary

**Exact algebra; bounded validation:** an admitted width-`D` occurrence has
`X=r+2^D u` and `Y=t+3^D u`. Its inverse is
`X=(2/3)^D Y+r-(2/3)^D t`. For the composed predicate
`F(m)=min(C,A*m+B)`, `A=(3/2)^D`, the affine offset is
`B=3*A*r-3*t`. Thus `Z=m+3X` removes that offset; only the cap carries
independent predicate information beyond the exact occurrence.

For an ordinary finite source covered by the input width, subsequent source
chunks are zero. The translated midpoint still need not have zero high bits.
The normalized interval is `(3*t/A, (C+3*t)/A)`; positivity is equivalent to
`C>0`. Finite source checks support the cancellation and ordered interval
nesting. A recursive D8 selector supports balanced construction for admitted
blocks, while its source-dependent composition work leaves a logarithmic total
construction bound unproved. The candidate is not the production scheduler.
**Open theorem:** every positive finite source must eventually leave the nested
interval. Monotonicity alone does not prove crossing, and Mahler failure still
does not imply Antihydra ledger failure.

[Patch review and validation](../sprints/week-of-2026-09-27/antihydra-mahler.md#mahler-recursive-source-pullback-review).

### Earlier joint-observer audit

The [joint audit](../../devtools/experiments/antihydra/joint_future_quotient.py)
combines suffix, prime buckets and deck/chart views of admitted source edges.
High-fiber and fractional probes range over finite initial families, not a
single blank-tape trajectory. Full keys observe a completed edge and are tested
against subsequent continuation; they do not predict that edge without construction.

At source 13, width 4, exponent 3 and suffix `(1,2)`, fractions `885/2048`
and `1935095/4194304` share the current clause but disagree on next-event
safety. This witness rejects that observer identity for exact continuations.

**Checked algebra:** [Mahler_Joint_Quotient_Algebra](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Joint_Quotient_Algebra.thy)
proves suffix composition, base-three encoding modulo 729 and distinct lane
laws. Partition completeness and legal-continuation closure remain open;
no experiment publishes a pump or merges production sources.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#joint-future-observer-experiment).

## Bounded projection publication

The projection adapter references the cursor's sealed bounded image; it checks
source, action, projection and exact endpoint before publication. Eliminating
a duplicate roof chain does not eliminate bounded physical discovery or prove
the source-7 barrier.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#bounded-projection-publication).

## Checked arithmetic and cylinders

[`Antihydra_Family_Iteration.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Family_Iteration.thy)
proves the total skew equation, centered orbit, block composition, exact minimum
prefix guard, and guarded agreement before the first failed block. The latter is
conditional on remaining before failure and does not prove all-time safety.

**Checked named-event contraction:** for `D=2^k(2M+1)`, the centered word
`0^k1` returns `3^(k+1)M+(3^(k+1)+1)/2`, with ledger delta `2-k` and minimum
`-k`. The three `antihydra_punctured_event_*` lemmas in
[`Maximal_Run_Arithmetic`](../../proofs/isabelle/integration/dyadic/integration_dyadic/Maximal_Run_Arithmetic.thy)
reuse the homogeneous run and source-step owners. They justify one admitted
event; they do not prove future event discovery or identify anonymous roots
with ordered successor occurrences.

[`Antihydra_Arithmetic_Cylinder_Lift.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Arithmetic_Cylinder_Lift.thy)
identifies family bits with a dyadic source word and proves exact demanded
cylinder composition, split, bit, and ledger projections. These results assume
the admitted arithmetic source; they do not generate a literal macro word.

[`Antihydra_Mahler_Skew.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Mahler_Skew.thy)
proves centered return, numerator and minimum-prefix composition, and the
one-return kernel coefficients. The associated-action refinement
[`Antihydra_Mahler_Associated_Action.thy`](../../proofs/isabelle/integration/antihydra_mahler/integration_mahler/Antihydra_Mahler_Associated_Action.thy)
proves source coefficients determine the defined Mahler action. It also proves
that the centered word `11` has distinct Mahler and ledger outcomes, so a Mahler
failure must not be reported as Antihydra halting.

**Checked finite-action theorem:** `mahler_centered_11_actual_tail_cap`
proves that every finite continuation by legal bit actions after `11` retains
the cap `3/2 * scale + offset < 0`. Its induction uses
`mahler_negative_cap_preserved`; it concerns the actual capped actions, rather
than an uncapped replacement tail. This supports the root-action cap reduction.
The source-to-action constructor and cache publication invariant still require
their own refinement; the theorem makes no all-time safety claim.

### Ordered decimal bands of powers of five

To read a power of five as continued-fraction coefficients, write its
decimal digits from left to right and add one to each. For example, 125
contributes 2, 3, 6 in that order. A complete product appends the rows
in increasing exponent order. A polynomial question can instead pull
the requested expression back through each matrix. A constant response
then needs no intervening products.

A different question asks how many allowed inputs send a given point
to different destinations under two ordered rows. There are six starting
points modulo five, including infinity. The [projective count and parity
options](../cli-continued-fractions.md#projective-disagreement) distinguish how many inputs
disagree from whether that count is odd. Neither result recovers the
ordered integer product.

A three-digit block can often be reused before its individual digits
are read. Multiplying 001 and 201 by five gives the same local digits
005, but 201 passes a carry of one to its neighbor. For parent
$200h+r$ with $0 \le r < 200$ and incoming carry $i$ from zero to four,
the [ordered block law](../proofs.md#ordered-power-of-five-tiles)
gives local value $5r+i$ and outgoing carry $h$. Keep leading zeros on
internal blocks. The top block alone uses its actual decimal width.

For a positive width $w$, let $B=10^w$. A finite diagonal lift $Q$
emits the ordered row values $u_i=\lfloor Q/2^i\rfloor\bmod B$ for
$0\le i<h$. Two lifts have identical observations on all $h\ge1$ rows
exactly when they agree modulo $B2^{h-1}$. The first observation fixes
the low bit because $B$ is even. Removing that bit reduces the comparison
to the remaining rows. Consequently a lag $p<h$ repeats the complete
overlap exactly when $Q-\lfloor Q/2^p\rfloor$ is divisible by
$B2^{h-p-1}$. Each row contributes exactly $w$ digits, including leading
zeros. The continuant multiplies those digits in MSD-first order and
appends the residual rows after the last complete period.

A settled suffix of $5^n$, for $n\ge w$, has value
$5^w(5^{n-w}\bmod 2^w)$. At width three, the two phases select
$125$ and $625$. Both end with the same ordered action for $25$, whose
matrix has rows $(19,3)$ and $(6,1)$ under the coefficient convention
$e\mapsto e+1$. Their hundreds digits select distinct full products.
Significant width and the physical cut remain separate assumptions on
each use of the suffix. [Finite phase and separation proofs](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_CF_Low_Period.thy)

For a settled suffix of width $w\ge3$, the physical half-period
$2^{w-3}$ changes the leading decimal digit by $+5$ or $-5$ and preserves
the lower digits. If the matrix has lower row $(c,d)$, its upper row
therefore changes by $\pm5(c,d)$. For an observation modulo $m$ with
upper-row weights $(u,v)$, put $q=m/\gcd(m,5)$. A half-period is valid
when every settled lower row satisfies $cu+dv=0\pmod q$. This gives an
upper bound on the observation period.

At width three the positive-coefficient condition is $19u+3v=0\pmod q$.
For instance, weights $(2,-11)$ give 11 on $125$ and 36 on $625$ modulo
125. The raw-digit lower row $(11,2)$ would merge those observations.
At width four the lower rows are $(44,7)$ and $(139,22)$, so the first
row and their difference $(95,15)$ generate the same lattice.
Subtracting three times the first row from the second gives $(7,1)$.
Subtracting seven times that vector from the first gives $(-5,0)$. With weights
$(1,3)$ the upper rows for $0625$ and $5625$ give 233 and 1258, equal
modulo 25 and distinct modulo 125. Raw-digit matrices would give 17
and 567. At widths five and above, two lower rows separated by half the
period of the **lower word** have determinant of magnitude five: only its
leading digit changes and the remaining factors are unimodular. At a
quarter of that period the remaining factors agree modulo five and the
leading digit changes by a unit modulo five. That determinant is coprime
to five. The index of the lattice spanned by all lower rows divides both
determinants, so the half-period condition reduces to $u=v=0\pmod q$.

In a fixed product $LMR$, an entrywise linear observation with
weights $W$ acts on $M$ with weights $L^{T} W R^{T}$. A varying context
requires a joint phase check. These statements concern the selected
stationary suffix at its authenticated cut.

For adjacent spans, write each row as the ordered product of its changing
head and settled suffix. Let $P_i$ be the complete row product on span
$i$, let $C_i$ be the ordered product of its suffixes, and put
$K_i=P_iC_i^{-1}$. Every digit matrix has determinant $-1$, so these
inverses exist over the integers. The normalized product on two spans is

$$
P_1P_2(C_1C_2)^{-1}=K_1 C_1 K_2 C_1^{-1}.
$$

This identity keeps each suffix in chronological order even when a width
birth changes the next head. Powering a return still requires a source
law for the normalized head response and its interior cuts.

## Shared Collatz F5 spatial action: checked transfer

The shared [carry/F5 owner](../../src/number_compiler/arithmetic/carry/collatz_f5_quotient.py)
applies to `D=a-1` with `D'=floor((3D+1)/2)` and `a'=D'+1`.
Its 15 leaf and 17 spatial classes observe carry response and additive phase;
that phase is not a whole-numeral jet or a source identity.

For `D=u+2bv`, let `e=(3u+1) mod 2b` and `c=(3u+1) div 2b`. Then

\[
D'=\lfloor e/2\rfloor+b(3v+c),\qquad a'=D'+1.
\]

`mahler_spatial_low_block_transport` and
`antihydra_centered_spatial_low_block_transport` in
[Mahler_Spatial_Carry_Pump](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Spatial_Carry_Pump.thy)
prove this complete low-block/high-boundary transport; radix 64 uses `b=32`.
Supplied repeated spatial blocks admit powering. This does not select future
source events or prove the Python F5 tables' complete temporal refinement.

At a moving binary cut, the boundary shifts down by one bit per tick.
For example, start with `D=139`, whose upper part at bit 6 is `2` and
lower part is `11`. Two ticks give `314`, whose upper part at bit 4 is
`19`. The upper contribution is `3² × 2 = 18`, and the evolved lower
part contributes the remaining `1`. `mahler_moving_cut_carry` proves
this split and the strict upper carry bound. Equal full upper quotients
at the two possible carry extremes fix the intervening reads. The
signed physical decimal field needs its correction before discarding
the low bits, as shown by `antihydra_signed_moving_cut`.
[Moving cut and signed correction proofs](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Spatial_Carry_Pump.thy)

The bounded Mahler source observer now folds its column maps through this same
carry/F5 owner. Temporal jet forgetting also holds before further shared
continuations; ordered safety remains a separate consumer. See the
[transfer and verification record](../sprints/week-of-2026-09-20/antihydra-mahler.md#f5-observer-and-safety-transfer).

For an odd centered source `U`, with `a=v2(3U+1)`, the next odd event is

\[
U'=3^{a-1}(3U+1)/2^a,\qquad E'=E+3-a.
\]

The extra factor distinguishes this law from accelerated Collatz. Fractional
safety, ledger safety and all-time non-halting remain separate obligations.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#shared-collatz-f5-spatial-action-checked-transfer).

## Literal and barrier boundary

[`Antihydra_Literal_TM.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Literal_TM.thy)
checks startup and the exact halt boundary.
[`Antihydra_Macro_Grammar.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Macro_Grammar.thy)
proves the translated two-run startup invariant, including the empty left run,
and checks each read and write through the prescribed sweeps. Each live
macro ends at the next section, with the separator one cell to the left.
The parity proofs give the exact new mark runs, displacement and directional
clocks, and exclude intervening sections. The odd zero-ledger case reaches
F/0 at the first stop, with no intermediate return.
[Even and odd section returns](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Section_Returns.thy) ·
[Odd terminal branch](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Literal_Suffix.thy)

`antihydra_blank_safe_returns` relates each safe arithmetic index from
blank startup to the actual tape section at its exact clock.
`antihydra_blank_first_physical_failure` places the first failed arithmetic
update at the first F/0, which adds no physical tick.
[Blank-run refinement](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Return_Refinement.thy)

[`Antihydra_Source_Barrier.thy`](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Source_Barrier.thy)
proves `source_bound_barrier_soundness` for a supplied valid barrier.
`source_seven_all_time_barrier_exactly` is an equivalence: it does not construct
the barrier. Source-7 non-halting remains an open research question. The
shipped arithmetic and finite physical contracts have separate release checks.

The rational affine chart format cannot certify this barrier. The checker
requires both choices of the next quotient bit whenever their rational
inequalities hold. Once the height is large enough, these choices can lead to
residue one and keep choosing an odd label until the ledger goes negative.
This continuation belongs to the chart model. An all-time certificate needs
a guard that follows the higher bits of the actual source.
[Rational chart obstruction](../../proofs/isabelle/integration/antihydra_mahler/chart_obstruction/Antihydra_Rational_Chart_Obstruction.thy)

## Production boundary

The [shared temporal-reuse law](collatz.md#shared-temporal-effect-reuse)
allows compatible admitted sources to share complete cylinder effects. Reuse
preserves the minimum-prefix ledger and first-failure descent. A repeated
macro whose first return makes the ledger negative still fails at that return.
The total arithmetic sequence continues.

Mahler's finite associated action is a projection of the authenticated root
skew. The projection retains separate source, fractional safety, and ledger
conditions. Across changing residues, F5-based normalization requires its
own transport law. Reusing a retained parity word saves branch discovery,
while a fold over every represented step still takes linear work. See the
[dated carry integration](../sprints/week-of-2026-11-01/antihydra-carry-morphism.md)
for the implementation and measured scope.

The issued x15 morphism gives the physical diagonal phase from an exact
decimal shift of its admitted endpoint. A cut at or below the shift has zero
residue. A cut above it uses only the requested endpoint suffix.
[Registered diagonal carry refinement](../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Diagonal_Carry_Refinement.thy)

A weighted Hermite section over a full physical 5-primary fibre needs an
admitted cyclic action, an aligned stride, and a fixed two-primary response
through the requested section. Extending source admission to this section on
the live Antihydra path is open.

Finite bounded barrier searches and observed nonhalting prefixes are evidence
only. They neither prove all-time nonhalting nor refute a future source-global
certificate.

## Original Mahler fractional safety

### Signed current-tail boundary

For a chronological bit word of length `n`, let
`C = sum(e_j 3^(n-1-j) 2^j)` and `N = 3^n - 2^n - 2C`.
This is a projection of the existing source skew, not another source state.
A tail with remainder in `[-1,1]` lies in
`[(N-2^n)/3^n, (N+2^n)/3^n]`:

- `N > 2^n`: the **current tail** is positive for every such remainder.
- `N <= -2^n`: the current tail is nonpositive.
- Otherwise: refine the cylinder. Endpoint equality stays unresolved on the
  positive side; nonempty binary words exclude both equalities by parity.

The cone coordinates `A=N+2^n`, `B=2^n-N` obey
`0: (A,B) -> (3A,2B-A)` and `1: (A,B) -> (2A-B,3B)`.
Their homogeneous run powers use only `2^k` and `3^k`; the implementation
reuses shared binary composition and preserves the original fractional guard.
It powers a supplied run, without claiming to discover future source runs.

**Checked finite algebra:**
[Mahler_Cyclotomic_Boundary](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Cyclotomic_Boundary.thy)
proves the signed-source bridge, enclosure, absorbing sign regions, cone/run
laws, the Vieta identity and boundary-exit selectors. Its three-word six-bit
lemma retains an explicit no-adjacent-ones assumption; a separate finite lemma
partitions the existing 18 survivor residues into 15 positive and three boundary
cases. The bounded-remainder premise remains explicit. It is not a proof
that every source has a globally admissible infinite continuation.

**Finite experiment:** the six-step census reproduces 15 positive
current tails and boundary residues `{9,13,45}`; twelve steps split into 198
positive tails and `{521,777,2569}`. Boundary-only refinement through depth 500
keeps two to five cylinders from depth six onward. Neither a uniform frontier
bound nor exclusion of positive natural sources follows from this experiment.

Positive current-tail terminals must **not** replace all-shift fractional
safety: the word `0011` has a positive time-zero tail but an empty fractional
guard. The full interval census below remains a separate oracle and theorem.
[Implementation and verification](../sprints/week-of-2026-09-27/antihydra-mahler.md#signed-mahler-current-tail-boundary).

### All-shift fractional intervals

The all-shift condition concerns real numbers. Write `x = D + t`, with
`0 ≤ t < 1/2`. Safety through
`N` means `frac(x (3/2)^n) < 1/2` for every `0 ≤ n ≤ N`. It is equivalent to
the interval constraints

\[
D_n\le x(3/2)^n<D_n+1/2,
\qquad D_n=\operatorname{mahler\_orbit}(D,n).
\]

- **Finite cylinder classification:** 46 of the 64 integer-part residue
  cylinders are empty after six steps; 18 survive. The rejection includes
  every high fiber `D = r + 64k`, rather than only 64 individual integers.
- **Necessary all-time condition:** every scaled value of a candidate must
  have its integer part in one of the 18 surviving residue classes.
- **Uniqueness:** each half-unit cell contains at most one all-time candidate.
  This does not establish that it contains none.
- **Open obligation:** exclude all positive candidates, or supply one;
  the surviving residues are not a closed autonomous transition system.
  For example, sources `0` and `64` have the same initial residue, but their
  sixth iterates have residues `0` and `25`. Symbolic high-fiber information
  determines which transition is taken.

The adapted [safety theory](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Safety_Cylinders.thy)
uses the existing `mahler_orbit` and `mahler_D_step`, without duplicating the
source recurrence. [The 64 interval certificates](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Generated_Mahler_Safety.thy)
are propositions replayed by Isabelle, not trusted numerical table entries.
Their upstream file hashes are recorded in their headers. The owning session
is `Mahler_Safety_Cylinders`; the [proof index](../proofs.md) gives its build.
The finite certificate session and oracle audits are checked; focused build
evidence remains distinct from aggregate release validation.

[Dated evidence](../sprints/week-of-2026-09-20/antihydra-mahler.md#original-mahler-safety-build-evidence).

**Predicate separation:** all `7 ≤ x < 7.5` fail fractional safety within two
steps, while the source-seven Antihydra ledgers at those steps are `0, 2, 4`.
[The separation theory](../../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Safety_Ledger_Separation.thy)
states this exact witness. The lemma `source_seven_not_Z` concerns fractional
safety. The all-time ledger question for source seven and the possibility of
a Z-safe tail joining a later centered state remain open.

**Conditional first failure.** For positive centered source `D`, suppose
`D+t` is Z-safe at every tick with `0 ≤ t < 1/2`. On that same integer orbit
every finite initial ledger balance has a first negative tick. A two-tick
odd return forces the next odd return to take at least six ticks. Together
those returns lose at least two ledger units. If the ledger stayed nonnegative,
its least balance among odd ticks would force every subsequent odd return to
take three ticks. Its neutral update satisfies `8(19D'+9)=27(19D+9)`, forcing
arbitrarily large powers of two to divide the positive initial `19D+9`.
The [conditional theorem](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Conditional_Halt.thy)
requires an all-time Z-safe tail as a premise. The bounded cylinder controls
and the standard source-seven halting question retain their separate scope.

## Joint source, prime and carry transport

The [source-safety prototype](../../devtools/experiments/antihydra/source_safety.py)
now constructs a block for the entire family
`x = r + 2^n k + t`, with natural `k` left symbolic. It retains the exact
half-open interval for `t`, the integer endpoint at `r`, the affine fractional
action, and the distinct ledger minimum/delta. It uses the existing
`SaturatingAffineAction`, primitive Antihydra arithmetic kernel and resource
ledger. An iterative worklist constructs requested source residues; no
diamond-tree event menu is supplied to it.

To compose blocks with endpoints `d` and `e`, it solves the routing equation

\[
d+3^n\ell=s+2^m h,
\qquad 0\le\ell<2^m.
\]

The composed input residue is `r + 2^n ℓ`, endpoint is `e + 3^m h`, and
its guard is the first interval intersected with the affine pullback of the
second. The solver checks the routing equation before publication. Empty
guards stay empty; equality at the lower bound remains admitted and equality
at the upper bound remains rejected. All parenthesizations are checked
against the same canonical source/extent key. This is an executable finite
research constructor, not a replacement production scheduler or a proved
arbitrary-horizon compression bound.

### Source-selected diamond events

For a positive centered source `D = 2^k u`, with `u` odd, the source parity
block is **k zeros followed by one**. Its length is `q = k + 1`. This differs
from the odd-then-zeros convention used by the earlier Hensel event observer.
With `w = 4t`, the exact affine endpoint and complete fractional guard are

\[
w'=(3/2)^q w-2,
\qquad 2\le(3/2)^q w<3.
\]

The guard checks intermediate times, not only the endpoint. The original
diamond tree's `(2,6)` guard for this scaled quantity is larger. At `w=1`,
`D=2` admits `q=2`, while `D=4` and `D=8` fail their source-selected `q=3`
and `q=4` prefixes. The `q=3` endpoint alone is inside the fractional-safe
interval, making it an explicit regression for omitted intermediate guards.
These are scoped source/guard comparisons, not a refutation of a complete
source cylinder or an identification of the archived difference-field root
with the Antihydra source.

The [transport theory](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Source_Cylinder_Transport.thy)
uses the existing `mahler_orbit` and proves source routing, chronological guard
composition, endpoint composition and arbitrary natural high-fiber transport.
The [event-safety theory](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Source_Event_Safety.thy)
states the exact source-selected event guard. Both belong to
[`Mahler_Source_Transport`](../../proofs/isabelle/integration/antihydra_mahler/ROOT), a focused child of `Mahler_Safety_Cylinders`.
The focused sessions check the mathematical constructor rules. Production
worklist refinement and an arbitrary-horizon construction bound remain open.

[Dated evidence](../sprints/week-of-2026-09-20/antihydra-mahler.md#source-cylinder-transport-build-evidence).

### Conditional prime and carry observations

[The joint observer](../../devtools/experiments/antihydra/source_observers.py)
reproduces the supplied 67 stable prime possibility buckets and uses the
compiler's actual multiply-by-three and pair-sum carry functions. Every lane
consumes the **same source-selected q**. The prime buckets do not independently
choose phases. Carry observations retain emitted-value and subtraction
dependencies, with an explicit column budget and work counters.

The imported prime bank applies to dyadic `w=A/2^Q`. Its exact action is
`A' = 3^q A - 2^(Q+q+1)`, with `Q' = Q+q`; prime-lane results are checked
against that same rational endpoint. The interval transport covers arbitrary
real `t`, but a residue of an arbitrary real number is not silently assigned
to this rational observer. No prime-bucket pruning of general real candidate
families has been justified. Bucket and carry equivalence are finite executable
checks, not a claimed Isabelle safety quotient.

### Bounded refinement and the all-time boundary

This covers all high fibers of every retained residue, without enumerating
every integer source. It reports work and partial results on budget refusal.
Its result remains `FINITE_PREFIXES_ONLY` or `BUDGET_EXHAUSTED`, never an
all-time safety or non-halting certificate.

The bounded refinement census preserves full high fibers but grows the
number of retained cylinders. It is finite constructor evidence, not a
compression theorem.

[Dated evidence](../sprints/week-of-2026-09-20/antihydra-mahler.md#fractional-refinement-census).

For every finite horizon `N`, the positive real `x_N=2^N` is safe through
`N`: each observed value is the integer `2^(N-n)3^n`. The witness changes
with `N`. Consequently extending a uniform finite census until all positive
sources disappear cannot complete the global proof. A source-dependent
well-founded exclusion or a realizable all-time invariant remains necessary.
The separate Antihydra ledger barrier also remains open.

### Reachable event grammar and candidate pumping

- **Implemented bounded construction:** [future_grammar.py](../../devtools/experiments/antihydra/future_grammar.py)
  extends the source-safety workspace. An edge labelled `q` restricts the
  *current* integer source to `2^(q-1) mod 2^q`, solves that restriction on the
  original high fiber, and intersects the complete chronological guard.
- **Joint observations:** deck, original high fiber, telescoping coefficients,
  diamond event, prime buckets, cyclotomic phases and multiplication/subtraction
  carry domains are bound to one concrete witness of the complete prefix.
  These observations remain projections; equality does not merge source clauses.
- **Exploration scope:** event exponents above the configured bound are reported
  `UNEXPLORED`. Samples are separate finite-family witnesses, not one common
  infinite source. The zero integer orbit has no first odd event and is outside
  this positive-integer event grammar.
- **Cost status:** binary repetition composes a supplied clause through the
  existing workspace. This does not discover an arbitrary future word cheaply.
  Carry readouts remain explicitly bounded references and are evaluated only
  when requested. Source blocks, edge retention, operand sizes, phase work and
  witness construction have counters; no arbitrary-horizon compression bound
  or complete Python allocator bound is claimed.

For a width-`L` clause with canonical source residue `r` and endpoint `d`, set

\[
P=3^L,\quad Q=2^L,\quad J=Qd-Pr\ge0.
\]

Its concretization retains every natural high fiber and the exact half-open
fractional guard `I`:

\[
\Gamma=\{r+Qk+t:k\in\mathbb N,\ t\in I\},\qquad
D'=(PD+J)/Q,\quad t'=(Pt-J)/Q.
\]

The event edge is a source restriction, not authorization to choose `q`
independently in the different observers. Cyclotomic lanes use the common
composed map `u'=P/Q*u-2J/Q` for `u=2t`. A rational fixed point is reduced
modulo a research-bank prime only when its denominator is invertible; otherwise
that lane is unavailable. Multiplier order and full affine order are separate:
when the multiplier is 1 and the translation nonzero, the affine order is the
prime itself. These conditional rational observations do not prune
arbitrary real members of `I`.

**Repetition obstruction.** A fractional cycle alone cannot admit a pump.
Define `H=(P-Q)D+J` for a positive integer source. Repeating the *same complete
clause* `n` times requires

\[
Q^n\mid H.
\]

Indeed `Q H(D')=P H(D)`, and `P,Q` are coprime. Here `H>0`, so arbitrary
repetition is impossible. The executable necessary bound is
`n <= floor(v2(H)/L)`. Independent bounded parity references also check the
reported maximal repetition count. This statement concerns a literal repeated
finite parity block. It does **not** exclude parameter-changing pumps, aperiodic
safe paths, or a quotient whose shared structure carries a changing source
parameter.

For example, the `q=3` clause has `P=27`, `Q=8`, `J=4`. Its fractional fixed
point `t=4/19` satisfies the full clause guard and survives every repetition of
that abstract fractional map. Starting at integer `D=4`, however, `H=80` gives
only one admitted repetition. The next source is `14`, which selects `q=2`.
Every finite repeated-clause cylinder can still have other positive witnesses;
changing those witnesses is precisely the source escape a pump must rule out.
The prime-19 fixed-point lane is unavailable because the denominator is 19,
not evidence of a vanishing residue. Its multiplier order is 1, but its
nonzero translation has affine order 19.

[Mahler_Reachable_Repetition.thy](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Reachable_Repetition.thy)
formalizes the telescoping obstruction and applies it to the existing
`mahler_orbit`, under the exact source-clause equation checked by the executable
constructor. It does not formalize the Python valuation routine, prove a general
future-language quotient, or decide original Mahler safety. The public CLI and
Antihydra ledger/non-halting gates are unchanged.

Finite grammar validation includes supplied-word powering and exact source
obstructions.

[Dated evidence](../sprints/week-of-2026-09-20/antihydra-mahler.md#reachable-grammar-validation-evidence).

**Open construction:** find and verify a parameter-transport rule preserving
source realizability, chronological guards and subsequent consumers through
all repetitions. No cycle in a derived carry/prime/fractional view is promoted
to that rule by this search. A successful general grammar closure and its
construction bound remain obligations, as they do for the unfinished 196
pumped grammar.

## Source transport

### Source parameters and finite safe/fail queries

The reachable grammar now retains each edge's high-fiber map explicitly.
For a prefix of width `L` followed by a source-selected event of width `q`,
the original free parameter restricts to `lift + 2^q*j`, and its value at the
event boundary becomes `high + 3^L*j`. The retained child residue and endpoint
must agree with these same maps. Prime, carry and cyclotomic readouts remain
projections of this admitted family; matching one witness does not merge two
families.

The finite transport model spells out the computed modular lift, high fiber
and strict affine interval pullback in
[`Mahler_Source_Cylinder_Transport.thy`](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Source_Cylinder_Transport.thy).
Its executable route theorem consumes an explicit inverse and the same
inverse/routing checks as the constructor. It does not prove Python's modular
inverse algorithm, the entire deterministic worklist, or the cost of discovering
the next source event. Those distinctions remain part of the proof boundary.

**Implemented finite production-algebra bridge:** `SourceBlock.skew` now uses
the production `SkewTransfer` type. Chronological source construction calls
its `then` operation, and the fractional affine action is derived from that
same transfer. Leaves reuse the production Antihydra arithmetic kernel.
The chart `a=D+1` sends centered residue `r` and high fiber `k` at precision
`N` to `((r+1) mod 2^N, k+(r+1) div 2^N)`; the wrap at the all-ones residue
is retained. `centered_finite_cylinder_conjugacy` in the same theory proves
the finite orbit identity, including the moving high fiber for every `n<=N`.
Fractional safety and physical ledger admission remain separate claims. This
finite bridge does not make the research worklist a production scheduler
adapter or construct the proposed multiplication macrotiles.

`finite_repeated_clause_transport` composes a supplied finite event clause and
retains its half-open guard. This is **finite reparameterization**, not an
invariant pump: repetitions of the `q=3` clause select original source classes
`4+8j`, `20+64j` and `404+512j`. Binary composition uses logarithmically many
combines, while the exact integers require linearly growing bit storage.

`first_failure` checks a fixed source and fractional coordinate against a
finite admitted block. It skips a safe block or descends to the first failing
child. Discovery of a previously unbuilt child remains charged. A reported
failure residual is relative to the canonical ceiling-integer trajectory;
after failure it need not be the ordinary fractional part. Research workspaces
and grammars now expose idempotent disposal and invalidate disposed handles.

The repetition theory also excludes an eventually repeating finite parity
word for a positive integer source. This does not exclude nonperiodic future
grammars. Total finite safe/fail coverage does not require every source to
survive forever: compact construction of source-derived changing events,
complete executable refinement, and all-time safety are distinct obligations.

### Spatial carry pumping and shared safe kernels

For a radix block of modulus `b`, value `u`, and multiplier `M`, write
`M*u = q*b+r`. Its complete multiplication effect on an incoming carry `c` is
`emit(c)=(r+c) mod b`, `carry(c)=q+(r+c) div b`. Both results are retained in
the [spatial constructor](../../devtools/experiments/antihydra/spatial_carry.py).
The carry function alone is insufficient: multiplying base-64 blocks 0 and 1
by 3 has the same all-zero outgoing carry map, but different emitted blocks.
For multiplier 729 on one base-64 limb there are more than two possible
outgoing carries; the implementation uses the general floor-affine map.

**Checked spatial pumping theorem:** once an identical repeated block has a
fixed carry `M*u+c=e+b*c`, then for every repetition count `n`,
`M*repeat_b(u,n)+c = repeat_b(e,n)+b^n*c`. The emitted numeral lies below
`b^n`, so this certifies both complete output and outgoing carry. See
`spatial_fixed_carry_repeat_complete` in
[`Mahler_Spatial_Carry_Pump.thy`](../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Spatial_Carry_Pump.thy).
It applies to supplied repeated spatial blocks, not repeated temporal events.

**Transient bound, proof sketch:** write `M*u=(b-1)h+s`. After `n` identical
blocks the carry is `h+floor((c-h+s*(1+b+...+b^(n-1)))/b^n)`.
If `s>0`, a geometric sum at least `M` puts this at `h`; if `s=0`, the
eventual value is `h` or `h-1` according to the incoming side. Thus
`ceil(log_b M)+1` is sufficient for valid ports. The implementation checks
the actual fixed point before publishing a repetition. The logarithmic
transient bound is not yet an Isabelle theorem, and this helper is not yet a
production source-SLP consumer.

**Implemented safe-consumer sharing:** `ReachableFutureGrammar.first_failure`
uses interned translated safe-block kernels while retaining source blocks and
failure paths. At width 4, residues 5 and 14
share a normalized safe kernel, yet fractional input zero first fails at
steps 1 and 2. This regression prevents treating safe-kernel equality as
complete future equivalence. The translated interval/output identities are
checked in the same spatial theory.

### Exact next-event range before child construction

The [event-domain constructor](../../devtools/experiments/antihydra/event_domain.py)
transports the admitted block's fractional guard to its endpoint, then uses
`w=4t` on `[l,u)`. A positive exponent `q` has a nonempty chronological guard
exactly when `2*(2/3)^q < u` and `l < 3*(2/3)^q`. The intersection criterion
is checked by `event_exponent_interval_admission` in the spatial theory.
The exponent predicates are monotone, so charged exact cross-products and
binary search return one contiguous integer range. A zero lower endpoint
gives an exact unbounded tail; a positive lower endpoint gives a finite upper
bound. This does not choose `q` for a fixed source: each demanded child still
requires the source-congruence construction.

The research search applies this range before child construction, avoiding
provably empty children. Bounded differential and poison tests support the
implementation; complete binary-search worklist refinement and all-time
closure remain open.

[Dated evidence](../sprints/week-of-2026-09-20/antihydra-mahler.md#next-event-domain-pruning-measurements).

## Primary literature and a mixed-coordinate grammar

The following external results were reviewed on 2026-09-20. They inform
potential constructions and remain separate from the registered Isabelle
theorems and source-seven machine question.

| Primary paper | Applicable result | Integration boundary |
| --- | --- | --- |
| Kopra, [Multiplication cubes and multiplication automata](https://arxiv.org/pdf/2211.15293), Theorems 4.11, 4.40 and Corollary 4.41 | Valid multiplication tessellations have endpoint-dependent path integrals. Natural-matrix macrotiles give surjective factors, and conjugacies when every row participates. | A mixed `(2,3)` tessellation is a candidate spatial owner for multiplication by `3/2`; admissible tiles and complete boundary labels must first be connected to our actual source transport. Endpoint integrals alone do not determine the interior or its first failure. |
| Kopra, [On the Trace Subshifts of Fractional Multiplication Automata](https://arxiv.org/abs/2005.05112) | For coprime `p>q>1`, multiplication by `p/q` in base `pq` has a trace conjugate to rational-base numeration; the full trace is not synchronizing and is not sofic. | Rules out an unrestricted finite-state presentation of that trace language. It does not rule out a parameterized source grammar, a restricted source trajectory, or compact finite blocks. |
| Akiyama–Frougny–Sakarovitch, [Powers of rationals modulo 1 and rational base number systems](https://perso.telecom-paristech.fr/jsaka/PUB/Files/RBNS-rev.pdf), Proposition 13 in this PDF | For coprime `p>q>1`, conversion from a fixed finite digit alphabet containing the canonical alphabet uses a finite sequential right transducer, with letter-to-letter transitions and a final-output function. The canonical integer language is nevertheless nonregular. | Supplies an independent spatial normalization specification after proving the encoding. It is not already the repository's binary or radix-64 transducer, and says nothing by itself about source-safe temporal pumping. |
| Akiyama–Marsault–Sakarovitch, [On subtrees of the representation tree in rational base numeration systems](https://arxiv.org/abs/1706.08266) | Source-rooted subtrees are distinct; branch evaluations form intervals, and bottom-word succession uses an infinite sequential transducer. | Supports retaining the source parameter alongside interval guards and high-fiber transport. Sharing normalized arithmetic does not identify source-tree nodes. |

The multiplication-cube paper also gives a precise encoding constraint
(Theorem 5.14): on the full two-sided configuration spaces, a continuous
value-preserving map from base `N1` to base `N2` cannot exist if `N2` has a prime
factor absent from `N1`. Thus a base-64 observer cannot be assumed to provide
a local, value-preserving base-6 reconstruction on that whole space. This
does **not** forbid exact conversion of finite source integers or a proved
restricted-source encoding. It does require an explicit bridge before a
radix-64 packet is used as authority for the mixed-coordinate dynamics.

<a id="next-executable-refinement-target"></a>

### Earlier mixed-coordinate proposal

The earlier mixed-coordinate macrotile proposal is described in the
[research archive](../archive/research/superseded-approaches.md#antihydra-and-mahler).
Its source-bound occurrence, strict guard and boundary agreement conditions
remain useful when assessing any proposed transport. The implemented arithmetic
owner and the scope of its proofs are described in
[one scheduler](#one-scheduler-for-arithmetic-and-finite-mahler-safety).

## Demanded history and the shared joint-adic chart

Arithmetic and Mahler consumers use the authenticated aggregate without copying
chronological segments. Physical/support demands retain those segments' source,
overwrite and first-failure checks. Zero copied segments is not zero retained
source support or zero construction work.

`source_macro_projection_correct` and `six_step_constant_three_lift` prove
finite endpoint/gain projection and six-step high-fiber multiplier 729.
`six_step_three_adic_high_fiber_forgetting` removes its contribution modulo
`3^h` for `h<=6`. It does not remove the integer high fiber, source-selected
offset or fractional guard. These projections cannot authorize successor
substitution or an all-time certificate.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#demanded-history-and-the-shared-joint-adic-chart).

## Recovered bounded tree-choice observer

The shared [branch quotient algebra](../../src/number_compiler/arithmetic/fields/branch_quotients.py)
retains at most six sibling indices from `{1,2,3}`. Length plus ternary code
preserves leading choice-1 symbols, giving 1,093 encodings. Composition keeps
the last six symbols; it neither selects an unbounded `q` nor admits an edge.

The 67 Mahler buckets sum 20 prime-lane partitions, not their joint product.
Sources 3 and 7 share a mod-5 bucket and Collatz gap 1, but targets 5 and 11
have different buckets. This rejects that single observer as a deterministic
successor identity. Archived suffix/bucket experiments also had continuation
conflicts; injectivity after adding supplied menu data did not prove closure.

The combined source-bound experiment is now implemented, with its limited
scope stated [above](#joint-future-observer-experiment). The earlier proposal
and archive audit are retained in the dated record. The shared minimum-prefix
and affine-threshold actions preserve the distinction between Mahler positivity
and Antihydra ledger safety.

[Implementation and validation record](../sprints/week-of-2026-09-20/antihydra-mahler.md#recovered-bounded-tree-choice-observer).

## Safety residual versus occurrence ports

The safety margin says how much room a prefix still has before it fails.
Two prefixes can have the same margin and still point to different places
in the source tree. The margin can answer the safety question for a supplied
continuation, while the source coordinates determine which continuation is
available.

For the finite Mahler safety consumer, the semantic residual is `FORBIDDEN`,
positive infinity at the empty prefix, or the exact positive rational margin.
An appended bit acts by
`m' = min(c_e, 3/2 (m-e))`, with `c_0=9/4`, `c_1=3/4`.
Nonpositive margins are forbidden, including equality at zero. The nonpositive
offset of every Mahler bit action makes failure absorbing under continuation.

**Implemented research construction:** the source-cylinder workspace now
composes this predicate action using the production `SaturatingAffineAction`
owner. Source residue, deck/lift and recursive occurrence ports remain
separate. Equal margins can have different ports without contradicting
right-congruence for the safety consumer. The public source-seven observer
already uses the same action algebra; this change does not add a second
production executor.

**Scope:** exact rational margins do not establish a finite all-depth state
bound or source-global reachability.

[Independent recurrence checks and patch audit](../sprints/week-of-2026-09-27/shared.md#recursive-dyadic-report-integration).

# Reverse/add source-bound temporal construction

## The operation and current result

A reverse/add step reverses the digits and adds the result to the original
number. In decimal, `196 + 691 = 887`, and the next step gives
`887 + 788 = 1675`. The initial seed is tick zero. The OEIS command `A006960`
uses this decimal source, so its index 1 is `887`.

The Q19 pair field records the sum of each mirrored pair of source digits.
For `196`, the outside pair gives `1 + 6 = 7`, and the center contributes
`9 + 9 = 18`.
The checked correction law can recover a remainder modulo a power of two
from a bounded suffix of authenticated rows.
It also needs the width and the carries entering from both ends. A pair
sum of nine passes an incoming carry through unchanged. The first different
sum fixes that carry, giving a reset that the readout can use.
[Affine proof](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Laurent_Producer_Refinement.thy),
[bounded validation record](../sprints/week-of-2026-11-29/reversal-suffix.md#november-30-bounded-dyadic-correction-controls).

Decimal seed zero has a direct dyadic readout. Reversal and addition
leave its single zero digit in place at every tick, so the source issues
the residue without building future rows. Its physical width stays one.
For nonzero seeds, a source-issued suffix still requires a rule that remains
valid after every admitted step and tracks physical alignment, both carry
directions and the first non-nine
reset across width births. Padding alone cannot align the addends. For
example, `01` and `10` have identical sums in a padded two-digit frame.
Once normalized to physical integers, their next reverse/add values are
`2` and `11`.
[Fixed-point and alignment controls](../../tests/sequences/reverse_add/execution/test_q19_zero_source_residue.py).

Matching widths also leave the next pair word ambiguous. In the seed-196
orbit, the pair words at ticks 38 and 39 each have the same inlet and
outlet widths. Substituting one for the other in the correction suffix
changes the tick-70 residue. The suffix checker now verifies the ordered
pair-word transitions using cached source actions. The caller still needs
a receipt that connects the suffix to the original seed.
[Same-width substitution control](../../tests/sequences/reverse_add/carry_boundary/test_q19_dyadic_residue.py)

## Reading guide

- The example above shows physical decimal ticks. The CLI also supports other
  radices. Decimal `--first-palindrome-within` searches a bounded interval.
- [Source authority and publication](#source-authority-and-publication)
  explains the admitted pair field and its bounded construction. General
  source-derived temporal closure and its construction bound remain open.
- [Carry cofactors](#carry-cofactors-at-a-width-birth) and
  [ordered carry correlations](#ordered-carry-correlations) derive the
  arithmetic at width changes. The pair field `P`, centered residual
  `Delta = P - 9 E_m`, and its derivative `(1-z)Delta` are distinct
  objects in those derivations.

The [reflected multiplier synthesis](rev10.md) covers `2rev10` and
`5rev10`. [Current release gates](../release-status.md) own validation status.

## Carry cofactors at a width birth

Let $f_s(u)=[s+u\ge b]$ and $d_s(u)=(s+u)\bmod b$. At an interior birth
cell, adjacent source sums $l,r$ and physical inlets $u,v$ give the new
pair sum $q'=d_l(f_r(u))+d_r(f_l(v))$. Its two carry responses are
$([q'\ge b],[q'+1\ge b])$, in order of the next inlet $c=0,1$.

Among decimal pairs, 161 always return zero, 161 always return one, and
34 return $c$. The remaining five have the following responses.

| Source sums $(l,r)$ | Next carry |
| --- | --- |
| $(0,9)$ | $u\lor c$ |
| $(9,0)$ | $v\lor c$ |
| $(18,9)$ | $uc$ |
| $(9,18)$ | $vc$ |
| $(9,9)$ | $(1-u)(1-v)+c(u+v-2uv)$ |

For $b\ge2$, a source sum other than $b-1$ fixes its outgoing carry, so
at least one inlet drops out unless both sums equal $b-1$. At double EQ
the responses for $(u,v)=00,01,10,11$ are $1,c,c,0$. A proven mixed
inlet therefore selects $c$. The cubic coefficient over the integers
is $-2$. At the center birth of $190999\to1190090$, all three inlets
equal one. The physical carry is zero, while deleting the cubic term
would give two modulo four.

For a quiet cell put $d=s\bmod b$ and $e=(s+1)\bmod b$. Taking the
difference between the two $c$ responses first gives the cubic coefficient
$[2e=b-1]-2[d+e=b-1]+[2d=b-1]$. This gives $-2$ at decimal sums
4 and 14 and $+1$ at ternary sum zero. These are local carry responses.
Further steps require the new source sums, cut positions, widths, and
the joint constraints on the inlets.

For free quiet ports, write $P_{uv}$ for pullback by the ordered digit
update with the two chosen inlets and $D=P_{11}-2P_{10}+P_{00}$. Over
the integers the full degree-$2k$ coefficient at initial sum 2, for the
terminal indicator $[s\ge10]$, is
$(-1)^k5^{\lfloor(k-2)/2\rfloor}$ for $k\ge2$. The finite identity
$D^4[c]=5D^2[c]$ on the 19 sums, together with the initial coefficients
1 and $-1$ at depths 2 and 3, gives the recurrence. Modulo five the top
coefficient vanishes starting at depth four. A selected coefficient uses
$P_{00}$, $P_{10}-P_{00}$ or $D$ according to its two port bits, composed
in physical order. Repeated equal factors can be powered in the chosen
ring. The free-port calculation allows inlet assignments that a physical
source may exclude.

## Ordered carry correlations

For a physical pair-sum word in units-first order, let $A_i$ and $B_i$
be the signs of the carries entering position $i$ from the units end
and the opposite end respectively. A carry bit $c$ has sign $1-2c$.
Fixing the two external carry bits selects one of four responses.
Each response sums $A_i$, $B_i$, $A_i B_i$, $A_i B_{i+1}$ and
$A_{i+1}B_i$ with positional weights $z^i$. The last two sums end
one position earlier.

At a join after $n$ positions, each half receives the other half's
outgoing carry on the adjoining port. The right interior starts at
$z^n$. Each adjacent channel has one cross-boundary term at $z^{n-1}$
when both halves are nonempty. Substitution of $z=\sigma+\epsilon$
in a truncated polynomial ring preserves the joins, including at
$\sigma=1$ and at nonunits. On an odd-width physical source the
reflected half omits the center already present in the first half.
Extending these spatial observations across a width birth requires
the successor pair field and its two boundary carries.

A finite family of even fields admits an explicit temporal contraction.
Write its units-first half as $17\,W\,11$, where the outer and inner
symbols are pair sums, and $W$ is a nonempty concatenation of the ordered
tiles $AABA$ and $ABAA$. Here $A=(1,9,5,9,1,3,7,3)$ and
$B=(1,9,5,9,5,9,1,3,7,3)$. Set $n=|W|$.
After three physical steps the half is $(8,7,11)$, followed by $n-2$
copies of 2 and $(3,10)$. Six further steps return the protected interior
to 2. The outer fringe is then $(4,9,6,9,9,6,6)$, followed by $n-7$
copies of 2 and $(4,5,4,8)$. A single center of 12 separates this half
from its reflection. These formulas include the changing physical width
and require both ordered collars.

The selected-width query can read the first two births directly from
the physical carry ports. For the checked U/V source above, it can read
all nine birth decisions from the source guard. The widths grow on ticks
0, 2, 4, 6, and 8. Selecting a later tick requires another source
certificate. The arithmetic shrink count is always zero since reverse/add
cannot decrease width.
[Nine-tick source and carry theorems](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Q19_UV_Nine_Refinement.thy)

The matching current carry correlations alone cannot choose the next
action. For example, 40 and 50 have the same width and current ordered
Gram response. They step to 44 and 55, where the next pair sums fall on
opposite sides of the carry reset. Similarly, treating a padded `01` as
a two-digit source would give 11 instead of the physical step from 1 to 2.
[Literal and mutated-source controls](../../tests/sequences/reverse_add/execution/test_selected_pair_width.py)

## Width and carry ports

### Periods conditioned on width and carry ports

For reverse/add, let $s$ be a raw pair sum, $a$ its low carry, and
$\beta$ the physical width birth. In a quiet row $v$ is the other carry.
In a growing row $v$ is the shifted high **emitted digit**. The next raw
sum is $(s+a)\bmod10$ plus $(s+v)\bmod10$ on a quiet row or $v$ on
a birth. Both cases induce $r' = ((2-\beta)r+a+v)\bmod10$ on the
residue. A complete repeated port word induces $r\mapsto gr+d$ with
$g\in\{1,2,4,6,8\}$. At the aligned boundary the possible eventual
period factors are $1,2,4,5,10$. Applying the same next port recovers
the exact raw sum from the residue. The physical sources
$1^k00\,8^k$ and $1^k55\,8^k$ have identical $k$ outer equality
pairs for every $k\ge1$, while only the latter grows on the next tick.

One protected three-column family has ordered sums $(c,9,18-c)$ with
$c=u+10h$, $0\leq u<9$, and $h\in\{0,1\}$. With the certified incoming
carries $(1-h,h)$, a quiet tick gives $(x,9,18-x)$ where
$x=2(u+1-h)$. A birth gives $(9,18-c',c')$ where $c'=8-u+10h$.
Rotation changes which exterior carries enter the block. Applying either
formula to a physical position requires the ordered source, those carries,
the preceding sum at a birth, and the actual width bit. After the first
quiet tick the quiet phase $1+x/2$ doubles modulo 11 on another quiet tick.

### First-birth aperture carries

Let $S$ be a valid symmetric decimal pair field whose first two coefficients
are $(17,q)$, and suppose its first step has a width birth. Read a finite
aperture $S_2,…,S_{n+1}$ in that order. At each coefficient retain the
low source carry, the previous source residue, and both possible responses to
the inward source carry. Each response is either the identity carry or a
constant. If both responses become the same constant, the carry entering the
born row at the two-column cut has that value for every continuation of the
unread source and born-row inlets. The conclusion applies to this cut after
one birth; it does not establish a later return or a first-failure position.

The Q19 guard join uses an exact selector-aware contraction of the
ordered responses. A non-EQ reset can identify the two responses at the
requested observation. When a continuation consumes a successor, its
ordered carry and emission remain tied to the selecting inlet.

### Finite Pascal summaries and carry-event evaluation

A finite MSB-first word has signed Pascal moments
`M_r(w) = sum_i (-1)^i binom(i,r) w_i`, reduced modulo a declared coefficient
modulus. Concatenation uses Vandermonde translation by the exact left length;
reflection changes both the sign and the binomial coordinates. The same law
can summarize a separately supplied Boolean marker stream. Digit thresholds
remain family-specific. A compressed spatial REPEAT composes these summaries
by binary powering; it does not certify temporal repetition of the source.

The carry-event Green sum also admits chronological Horner evaluation:
start with the first signed event, then apply `2` or `1+z` before adding each
later event. The event-width differences select those operators. This shares
the finite polynomial algebra with the
[comma normalization cut](comma.md#carry-normalization-and-source-action-authority),
while retaining distinct source admission, seam and clock refinements. Neither
an event window nor a moment vector replaces an authenticated future action.
For an admitted decimal pair source, an outer-carry proof potential in
`0..3` drops by one on growth and rises by at most one on a nongrowth step.
Thus `growth_count <= nongrowth_count + 3`. Every twelve admitted pair-field transitions have
at least five nongrowth steps, so the homogeneous input coefficient is zero
modulo 32. This erases that input contribution, not the subsequently emitted
forcing. A supplied event history still needs source admission before a
shorter window can be used.
Implementation, proof acceptance and measurements belong to the
[centered carry integration record](../sprints/week-of-2026-11-01/centered-carry-cli.md).

Modulo seven, `Phi6(z)=(z-3)(z-5)`. For a finite LSD-first polynomial,
`A=P(3)` and `B=P(5)` determine `c1=4(B-A)` and `c0=A-3*c1`.
The reverse-numeric projection and exact width recover the second evaluation.
The propagated carry word requires both forward root evaluations for each
incoming carry. If `W_r(B,b)=sum_i carry_i(b)*r^i mod 7`, chronological
concatenation obeys
`W_r(AB,b)=W_r(A,b)+r^len(A)*W_r(B,exit_A(b))`.
Symmetry of the complete source pair field does not make the propagated
carry symmetric. Reflection of a raw bank polynomial is valid only for that
complete symmetric field, not an arbitrary half-word or spatial interval.
Combining a residue `r mod 7` with the actual units digit `u` gives
`u+10*(5*(r-u) mod 7)` modulo seventy.

The carry port's affine input is the normalized successor `Y=X+reverse10(X)`,
not the original pair source `X`. If `g` is its terminal carry and `D` is the
authenticated directed carry defect, then
`reverse10(Y)=10^g*(Y-D)+g`. Its next normalized value therefore has residue
`(1+10^g)*Y-10^g*D+g` modulo seven. The source occurrence and its returned
value have different clock positions; the affine packet records that input
position and the following output position explicitly. This one-step law
does not supply an independently repeatable temporal action.

For example, the Q19 carry-domain, F9, five-band and carry-Phi6 projections
of `101` and `112` agree, while those projections of their reverse/add
successors `202` and `323` differ. This particular finite observer therefore
cannot be used alone as a physical-successor class ID.

### Spatial run responses versus temporal actions

For a supplied domain run `d^(n+1)`, let `e = carry_apply(d, c)`.
Idempotence gives incoming carries `c · e^n` and final carry `e` for either
entry bit. Spatial concatenation evaluates the right region with the left
region's exit. Reflection changes coordinates, not the physical carry direction.
`Reverse_Uniform_Runs.region_carry_run_output`, `region_carry_run_exit`,
`region_carry_spatial_join` and `region_carry_emission_refinement` prove these
laws and their connection to digit emission.

The research Q95 plane evaluator now builds only demanded `(region, entry)`
responses. It neither constructs both entry-output trees eagerly nor identifies
different entries in its memo. There are at most two demanded responses per
distinct domain node in one application; that bound is not a bound on newly
created temporal regions. The exact source occurrence remains part of the
application, separate from the three-element carry monoid.

The existing `FactoredTemporalPower` still constructs midpoint grammars and
executes each temporal successor. It is not `NF(A_B composed with A_A)`.
Closing a finite leaf arithmetic catalog, or proving the spatial run formula,
does not construct that normal form. Production admission still requires the
complete output/admission action, successor right-congruence and a construction
bound with midpoint realization forbidden.

[Measured spatial change and temporal boundary](../sprints/week-of-2026-09-27/reverse-add.md#demanded-reverse-carry-regions).

### Bounded completed-child construction

The decimal source-image adapter now has a bounded recursive fallback for rejected
same-carry chambers through 128 steps. Spatial parents combine admitted child
images; output consumes the resulting pair occurrence with forward carry.
This restores bounded exact queries, including seed-196 D20, without restoring
the deleted universal machine. The same-carry clause retains its existing scope.

The checked terminal-fold lemmas assume a valid pair stream. A full temporal
quotient also needs source-bound construction and an executable refinement of
the completed-child constructor. Historical measurements and their scope are
recorded with the implementation evidence.
[Integration and adversarial checks](../sprints/week-of-2026-09-27/reverse-add.md#september-30--bounded-completed-child-parent-joins).

## Source authority and publication

### Centered harmonic projections

The central pair-sum coefficient, incoming and outgoing normalization carries,
and growth bit select
the affine half-residue transformation. Its third output is the cumulative
sum of successive half differences. Replacing that sum with the final
half difference loses information. Chronological composition requires the
exact source, width and carry seams; matching current projected coordinates
does not supply the next physical forcing.

The [centered carry integration record](../sprints/week-of-2026-11-01/centered-carry-cli.md)
owns implementation and kernel acceptance. These conditional identities do
not establish a source-closed infinite temporal period.

### Admitted source pair

For the decimal reverse/add source, a pair cell is

\[
P_j = x_j + x_{m-1-j},\qquad 0\le P_j\le18.
\]

The carry is physical and directional:

\[
c_0=0,\quad y_j=(P_j+c_j)\bmod 10,\quad
c_{j+1}=\lfloor(P_j+c_j)/10\rfloor.
\]

`source_prefix_step` in
[`Cylinder_Source_Coboundary.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Source_Coboundary.thy)
uses the explicit premise `j < length ss`. `source_pair_valid_of_valid_pair`
requires the source digits to satisfy the digit predicate; its 196 corollary is
specialized to that valid source. `source_coboundary_emit` assumes both source
validity and the index bound before identifying the emitted digit with the
source coefficient plus the carry coboundary.

[`Cylinder_Source_Publisher.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Source_Publisher.thy)
proves support, symmetry, normalization, and `source_cylinder_next_step` for a
valid source pair. The theorem is a one-step publisher. It does not recursively
build the next admitted source object.

### Arithmetic objects and authority

The symbolic innovation arena transports exact expressions through reflection,
translation, doubling, addition, and residue projection. The corresponding
identities in
[`Cylinder_Innovation_Transport.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Innovation_Transport.thy)
are unconditional algebraic equalities. They do not prove that an arbitrary
arena node is a source occurrence.

Source authority therefore travels separately from the expression. A complete
certificate must bind at least:

- the original source atom and its occurrence;
- orientation and chart;
- radial exponent and precision;
- both exterior carry ports;
- active extent and growth seam;
- all thirteen typed output channels used by the next publisher.

The complete-interface model in
[`Reverse_196_Complete_Interface_Substitution.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Reverse_196_Complete_Interface_Substitution.thy)
proves simultaneous substitution reads one frozen environment and preserves
channel order and count. `reverse_196_two_publisher_steps_refine_two_steps`
assumes a valid source pair. These are refinement laws for an admitted packet,
not a constructor that produces every later packet.

### Checked implementation boundary

The installed code has exact source atoms, source carry ports, symbolic local
channel substitution, and rejection for stale or foreign handles. Arithmetic
projections may forget dependencies after an exact cyclotomic annihilation, but
that forgetting does not create source authority.

The missing theorem and implementation are one constructive statement: from an
admitted source occurrence, build the complete next temporal packet, prove it
has the source provenance listed above, and bound construction, demand, and
retained memory without evaluating the represented digit interval.

### Scope of negative results

Failures of an expression-only normalizer show that the attempted
representation was incomplete. They do not refute the complete source-bound
cylinder. Likewise, a local channel equality or polynomial identity cannot
authorize temporal substitution when extent, ports, orientation, or source
occurrence are absent.

## Forcing bases and live reduction

### Keep the bases distinct

Let `P` denote the pair field, let `beta` denote its forcing innovation, and let

\[
H=(1-z)\Delta
\]

denote its discrete derivative. The seven-symbol forcing alphabet belongs to
`beta`. It must not be silently assigned to `H`; integration would require a
modular prefix state in addition to the carry state.

[`Cylinder_Forcing_Alphabet.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_forcing/Cylinder_Forcing_Alphabet.thy)
proves:

- `forcing_no_growth_beta_in_alphabet` for source values bounded by 18;
- `forcing_no_growth_values_exact` for the exact no-growth values;
- `forcing_growth_beta_in_alphabet` for inputs `x,y <= 18`;
- `forcing_beta_difference_alphabet_exact` for the separate derivative
  alphabet.

The explicit theorem `reverse_196_beta_difference_counterexample` rejects one
incorrect identification of the derivative alphabet with the beta alphabet.
Its scope is exactly that identification. It is not a counterexample to a
complete cylinder with a valid integration state.

### Live modular reduction

At `bits` bits of precision, radial terms can be discarded only under the
stated divisibility assumptions. In
[`Cylinder_Live_Forcing_Reduction.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Live_Forcing_Reduction.thy),
`live_radial_scale_pruned` assumes `bits <= q`; `live_exponent_bounds` assumes
`q < bits` and `r <= 3 * (q + 1)`. The resulting
`live_growth_certificate_bounds` is therefore conditional on those exponent
bounds.

The actual-source premise now has a separate checked proof in
[`Reverse_Growth_Run_Admission.thy`](../../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_Growth_Run_Admission.thy).
For every valid symmetric pair field, `source_radial_growth_bound` proves
`r <= 3*(q+1)` for the actual trajectory. During growth its edge coefficient
`e` changes to `1 + e mod 10`. The rank assigning 3 to 18, 2 to 9, 1 to
10–17 and 0 otherwise decreases by one at each growth and increases by at
most three at a no-growth step. Summing this potential proves the bound.
`source_196_live_radial_age` consequently proves that a modulo-32 contribution
with fewer than five doublings is younger than 20 steps, including at later
196 occurrences. This bounds the age of a live contribution, not the number
of newly created innovations or residue-run boundaries.

[`Reverse_Carry_Suffix_Refinement.thy`](../../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_Carry_Suffix_Refinement.thy)
connects that erasure to the actual punctured carry producer. Its chronological
Horner recurrence uses multiplier 2 on quiet rows and `1+z` on growth rows,
with signed forcing determined by incoming and reflected outgoing carries.
After five actual quiet rows, the zero-initial-field fold agrees modulo 32
with the source-generated endpoint. The canonical `0..18` coefficient bound
lifts this agreement to exact coefficients. The premise is an authenticated
source trajectory, not five arbitrary historical carry masks.

Terminal growth does not require the first outgoing carry to be one:
`[9,18,9]` has incoming/first outgoing carry zero, grows, and produces pair
field `[10,8,8,10]`. The proof and executable regression retain this case.

For decimal pair cells, `live_pair_residue_exact` assumes `pair <= 18` before a
mod-32 residue determines the exact small value. `live_local_carry_from_pair`
then recovers the physical carry. A numeric residue in `0..18` is not, by
itself, a certificate that the residue came from an admitted source pair.

Cyclotomic projection may prune a dead radial subtree before visiting its
unresolved atoms when exact transport proves the factor vanishes. A shared node
that also has a live occurrence remains live. This is dependency forgetting in
an arithmetic projection; it does not promote the projection to a source
certificate.

### Consumer contract

The residue/carry transducer consumes a supplied compressed word of **pair
values modulo 32**. It does not consume `H`. A future direct consumer of `H`
would need a finite kernel containing at least the mod-32 prefix state and the
two carry states, plus a proof that the initial prefix and terminal boundary
match the admitted beta word.

The missing bridge is a source-authorized constructor for the compressed
`P mod 32` word over the full live extent. Once supplied, the existing finite
transducer can compute carry behavior without walking represented positions.

### Exact finite centered constructor; temporal pump still open

**Finite spatial projection:** the carry-border observer has one all-equality
identity and twenty active classes `(o,p,f)` in F2 × F2 × F5. At even width,
composition is `(o,p,f)·(O,P,F)=(O,p,f+F-o(1+P))`, with arithmetic modulo five
in the last coordinate. Centering at `u=f-o(1+p)` gives repeated-block
harmonic `o(1+p)+n*u`. The
[existing research owner](../../devtools/experiments/reverse_add/carry_harmonic_ports.py)
checks this projection independently of carry occupancy. Odd-width joins
still require phase transport; the active zero harmonic is not the identity.
These output functions do not recover the source word or authorize temporal
successor substitution. Validation belongs in the
[weekly audit](../sprints/week-of-2026-09-27/shared.md#punctured-port-integration-audit).

The research-only
[`CenteredFutureGrammar`](../../devtools/experiments/reverse_add/centered_future.py)
closes the finite arithmetic loop: symbolic centered residual, modulo-32
interval quotient, reset/birth recovery, reflected innovation, next residual
and output. Original source geometry and every published state are bound to
scoped handles. The former carry-SLP-to-polynomial round trip has been removed
from this consumer. The polynomial laws are in
[`Reverse_Centered_Future_Grammar.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_forcing/Reverse_Centered_Future_Grammar.thy);
they do not refine the entire Python constructor or establish temporal pumping.

**Implemented direct recovery:**
[`recover_centered_carry_events`](../../src/number_compiler/arithmetic/fields/live_carry_projection.py)
applies the existing three-element carry monoid once per cancelled residue
interval. On a non-neutral interval the first coordinate resets the carry;
all later coordinates have the same outgoing carry. A neutral interval
transports its incoming carry. It emits only signed changes
`R_i = c_(i+1)-c_i`, merges adjacent carry-one domains across differing pair
residues, and constructs `(z-10)Q` from their symbolic intervals. No represented
pair/carry word, carry SLP, or per-position scan is constructed. At physical
incoming zero, the terminal carry is the leading-one growth event.

The exact relation `(1-z)Q = R + c_0 - c_m z^m` retains the terminal seam;
the reset polynomial by itself omits that seam. Reflection acts on the
correction's coordinate chart and never reverses physical carry. Exact recovery
requires the admitted source bound `0 <= P_i <= 18`; a finite jet or a numeric
residue-range check alone cannot establish it. Arbitrary arithmetic packets
remain inadmissible as successor images.

The checked spatial obligations are constant-run carry idempotence,
`residue_constant_run_first_reset`, interval concatenation and
`residue_initial_carry_zero_correction` in the theory above. These concern
supplied spatial runs. They do not prove source discovery, the full executable
constructor, or a temporal compression bound. A span of `2^200` can be
expressed with four domain actions and two signed resets.

Spatial reset recovery does not prove a temporal pump or establish a
source-derived CLI cutover.

[Dated evidence](../sprints/week-of-2026-09-20/reverse-add.md#centered-carry-recovery-measurements).

### Spatial pair grammar and the repunit clause

The subsequent research prototype
[`PairSLPTransducer`](../../devtools/experiments/reverse_add/pair_slp_transducer.py)
uses the existing SLP arena for an exact pair-alphabet word. A spatial Mealy
transduction preserves emitted digits for both possible incoming carries;
structural reversal and synchronized addition then produce the next pair
grammar. All traversals use explicit work stacks. Equal carry maps never
merge distinct emitted words. Slicing a repeated child inside a single copy
has an explicit regression: it must not concatenate two overlapping pieces.

The executable six-step candidate for the actual decimal repunit family is
`2^m -> 661 · 2^(m-4) · 166` for `m >= 4`, where powers mean spatial repetition
and the field is written LSD first. Growth is two. The core returns to symbol
2 but its boundary has changed; this is **not** an invariant temporal pump.
Exact structural checks include `m=2^30`, and bounded literal checks cover
196 and seed 1. The Python grammar has no complete Isabelle refinement or
production source-occurrence authority.

Finite probes compress the represented spatial width but retain roughly
quadratic cumulative temporal construction. A small final grammar does not
erase the work needed to construct it; this remains a research reference.

[Dated evidence](../sprints/week-of-2026-09-20/reverse-add.md#pair-grammar-spatial-versus-temporal-cost).

## Carry transduction and event boundaries

### One physical carry direction

Decimal addition has one physical carry direction, from least significant to
most significant position. Reflected contexts are views of that same scan, not
a second physical carry. The append and projected-join laws in
[`Bilateral_Carry_Residual.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Bilateral_Carry_Residual.thy)
make this distinction explicit. `no_two_step_carry_on_unchanged_primitive_boundary`
has the narrow premise that the primitive boundary is unchanged; it is not a
general temporal-collapse theorem.

[`Bilateral_Cascade_Scan.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Bilateral_Cascade_Scan.thy)
proves that the finite-word bilateral summaries equal sequential folds and
emission. [`Cascade_Output_Elimination.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cascade_Output_Elimination.thy)
proves two-stage semantic equality only when the component soundness and
coverage assumptions hold. Functional overlap is proved separately.

### Carry forcing and finite palindrome searches

For reverse/add let $S$ be the full symmetric pair-sum field, including twice the middle digit at odd width. A quiet step doubles its homogeneous contribution. A width birth multiplies it by $1+z$. After five quiet steps, the homogeneous contribution vanishes modulo 32. In a source-issued twelve-step interval with this property, the signed carry forcing therefore recovers every endpoint coefficient exactly, since each lies between 0 and 18. Two sources with the same recovered field have equal subsequent emissions at the same positive offset. Equal XOR masks alone do not identify this field.

A first-arrival summary has a duration and either an offset in that interval or certified absence through its end. On adjacent physical intervals, a hit in the left interval is the first hit. After complete left absence, a right hit at offset $j$ has offset $|L|+j$ from the original source. An endpoint or a partially searched prefix alone supplies no absence certificate for its interior.

### Compressed residue transducer

For pair residue `p` in `0..18` and incoming carry `c` in `{0,1}`, the local
step uses `centered_carry_fn(p - 9)` and returns the outgoing carry. An SLP node
stores the result for both possible incoming carries. Concatenation composes
those two-state functions; repetition uses binary powering and never walks the
represented positions.

[`Cylinder_Residue_Carry_SLP.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_forcing/Cylinder_Residue_Carry_SLP.thy)
proves append, associative summary composition, repeat, and power laws under
the carry-bit premise. `residue_interior_jumps_telescope` covers the interior
sequence `c_(i+1)-c_i`. `residue_closed_jumps_exact` adds the terminal
`-c_m`; `residue_empty_high_closed_boundary` records that an empty word with
incoming carry one has the boundary word `[-1]`.

That final boundary cannot be dropped. If

\[
Q(z)=\sum_{i=0}^{m-1} c_{i+1} z^i,
\]

then the closed jump polynomial is

\[
J(z)=(1-z)Q(z)-c_0
    =\sum_{i=0}^{m-1}(c_{i+1}-c_i)z^i-c_m z^m.
\]

For a separate incoming carry `c`, the full carry event is
`C_Q = J + c` at degree zero. Thus an all-neutral run has
`C_Q=c(1-z^m)` while `J=-c z^m`. The two objects coincide only when the root
incoming carry is zero.

### Centered event laws

[`Cylinder_Centered_Clock.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Centered_Clock.thy)
proves the carry bit/range laws and `centered_self_advance` for positive length.
The first-reset, tail, outgoing, and jump-splitting lemmas assume the displayed
factorization of the run; they do not discover that factorization. The source
run results additionally assume valid source digits and index bounds.

Neutral spatial segments preserve carry. They are identities for spatial
composition, but elapsed temporal length and the terminal carry boundary remain
observable. This is why neutral-run cancellation alone cannot close the
publisher.

## Radial sections and sign extraction

### Finite radial sections

A radial packet has the form

\[
2^q(1+z)^r z^s P(k),
\]

with a bounded rational polynomial weight `P`. In
[`Cylinder_Radial_Sections.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Radial_Sections.thy),
truncation is proved in a ring satisfying `(2::'a)^bits = 0`.
`signed_section_chart` and `cartier_chart_transport` assume chart slope `+1` or
`-1`. These identities justify fixed-precision sections; they do not enumerate
or certify every integer coefficient of an unbounded source.

### Exact sparse zero certificates

[`Cylinder_Radial_Event_Clock.thy`](../../proofs/isabelle/shared/cylinder_algebra/radial/Cylinder_Radial_Event_Clock.thy)
proves exact zero certificates for grouped finite radial bases. The gap-worklist
soundness theorems are conditional: a successful search result is sound, and
prior blocks must already carry zero certificates. They do not prove that a
search succeeds or that every nonzero block can be localized cheaply.

Production uses the sound part: compatible packets with the same source atom,
orientation, chart and radial scale may cancel by exact polynomial identity.
A nonzero remainder is left unresolved. Polynomial identity testing does not
imply temporal closure.

### Common-growth elimination

For `h_(r,s)(k) = binom(r,k-s)` and pivot weight `P_p`, the first-order operator

\[
L_pf(k)=P_p(k)(k+1-s_p)f(k+1)
       -P_p(k+1)(t_p-k)f(k),\quad t_p=r_p+s_p,
\]

annihilates the pivot packet. Acting on `P_i h_(r_i,s_i)` yields

\[
\frac{N_i(k)}{r_i+1}h_{r_i+1,s_i-1}(k),
\]

where

\[
N_i=P_p(k)(k+1-s_p)P_i(k+1)(t_i-k)
 -P_p(k+1)(t_p-k)P_i(k)(k+1-s_i).
\]

The leading terms cancel, so `deg N_i <= deg P_p + deg P_i + 1`.
[`Cylinder_Radial_Hypergeometric_Elimination.thy`](../../proofs/isabelle/shared/cylinder_algebra/radial/Cylinder_Radial_Hypergeometric_Elimination.thy)
checks the shifted-binomial identity, common-growth sum rule, pivot elimination,
and an absolute-value propagation bound under the pivot-support premise.

Arbitrarily shifted binomial packets with differing growth parameters do not
form one blanket Chebyshev family over every overlap. The ratio

\[
\frac{h_{r_1,s_1}(k+1)}{h_{r_1,s_1}(k)}
\Big/\frac{h_{r_2,s_2}(k+1)}{h_{r_2,s_2}(k)}
=\frac{(r_1+s_1-k)(k+1-s_2)}
       {(k+1-s_1)(r_2+s_2-k)}
\]

need not be monotone with one orientation across arbitrary parameter choices.
The mixed-growth elimination operator remains exact algebra, but it does not by
itself isolate signs.

### Modular sign oracle

Lucas reduction computes each binomial coefficient modulo bounded small primes
without constructing the row. Chinese remaindering determines the signed
coefficient only under a supplied hypothesis `|a_k| <= B` and a combined
modulus `M > 2B`. Congruence cannot validate a false bound. The oracle is an
auxiliary arithmetic query: it has no source authority, and its tables, digit
work, integer bits, and retained memory are explicitly bounded.

For repeated common-growth elimination, the currently propagated bound has the
form `B_(j+1) = B_j (r+j+1)` on a positive pivot cell. A complete solution still
needs that initial bound and every transformation bound derived from the
admitted source, followed by a finite sign-isolation algorithm whose work does
not scale with the represented row length.

### Counterexample scope

Finite-jet examples only show that the chosen finite projection does not locate
all future signs. They are not counterexamples to a complete cylinder carrying
the source, boundaries, and enough state. Mixed-growth total-positivity failures
reject a blanket sign-variation argument, not the exact elimination identity.

## Complete temporal closure contract

### Composition law

[`Reverse_196_Complete_Interface_Substitution.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Reverse_196_Complete_Interface_Substitution.thy)
proves that all replacements read one frozen source environment. It also proves
composition and final restriction for a complete admitted packet, chronological
extent injectivity, one-step observer refinement, and two publisher steps under
source validity. A future implementation must refine this complete interface;
agreement of a subset of observers is insufficient.

The local Python channel pullback follows the same simultaneous-substitution
rule. Its extent and growth outputs are local activity predicates. They are not
whole-word length or cumulative growth, so composing local expressions alone
does not produce the complete packet.

### What the existing pieces establish

- Source carry and one-step publication are exact for valid, bounded source
  indices.
- Innovation transport and radial sections are exact algebraic projections.
- Pair-residue SLP summaries execute a supplied compressed word for both carry
  inputs and preserve the final boundary.
- The event normalizer can remove certified-zero radial blocks.
- Restricted D2, D4, and uniform regions have explicit arithmetic theorems.

None constructs the arbitrary-duration source grammar required by the next
step. In particular, first-nonzero discovery in `H=(1-z)Delta`, reconstruction
of the complete carry event, and publication of the next source occurrence must
be connected by one authenticated algorithm.

### Required constructive theorem

A sufficient result would provide an algorithm `build_packet(source, n)` and a
proof with all of these clauses:

1. it terminates or returns an explicit resource refusal before uncharged work;
2. success yields the complete interface above;
3. evaluation of every channel equals `n` sequential reverse/add steps;
4. the packet is admitted from the original source occurrence;
5. composition of successful packets preserves that admission;
6. construction, requested observation, and retained storage satisfy stated
   bounds without coefficient traversal, nonzero enumeration, temporal replay,
   or a hidden scalar future callback.

The production cutover cannot accept weaker premises. A proof of an algebraic
identity, a conditional carry consumer, or an exact result on one chamber is a
component, not this theorem.

### Rejected approaches and their scope

- A deferred symbolic normalizer remained open and exceeded the guarded budget.
  This rejects that prototype, not complete cylinders.
- A projected Mealy state omitted source and interface data. Its collision is a
  counterexample to that projection only.
- A source-ray cascade-output proposal lacked the full publisher refinement.
  Its failure does not show that source-bound temporal closure is impossible.
- Treating the derivative alphabet as the beta alphabet is contradicted by the
  checked 196 witness. Adding a valid modular integration state remains a
  separate possible construction.
- Polynomial zero certificates remove zero blocks but do not locate all
  nonzero events or prove their signs.

These boundaries are deliberate. Negative experiments should narrow the next
representation without being promoted to impossibility results.

## Restricted cylinders and production boundary

### Checked restricted regions

[`Cylinder_D2_Edge_Interior.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_D2_Edge_Interior.thy)
fixes the source form and assumes `m >= 3` for the chamber carry admission. It
proves exact first and second successors, reflection, and directional output in
that chamber.

[`Cylinder_D4_Carry_Admission.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_D4_Carry_Admission.thy)
splits the small lengths and proves `d4_q2_forward_admitted` under `m >= 3` and
`5 <= a <= 8`. The third carry theorem inherits the source specialization.
[`Cylinder_D4_Source_Formulas.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_D4_Source_Formulas.thy)
gives the corresponding explicit formulas; its terminal and growth statements
carry the same region assumptions.

[`Uniform_Pair_Field_Grammar.thy`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Uniform_Pair_Field_Grammar.thy)
proves successor formulas for uniform pair values at most nine and for the high
uniform branch. `uniform_no_growth_horizon` is conditional on
`uniform_no_growth_admissible`; it is not an unconditional horizon for every
source.

These theorems are useful grammar clauses. They cover their stated chambers and
can be selected after source authority establishes the premises. They do not
cover every later 196 packet, nor do they prove that a finite set of chambers is
closed under arbitrary temporal composition.

### Production admission rule

The installed publisher should admit only a clause with:

1. exact source provenance;
2. mechanically checked region premises;
3. the full interface output, including both ports and growth;
4. a successor result that remains in the grammar or carries an explicit next
   clause;
5. charged construction and retention.

A restricted clause may safely refuse outside its region. It may not route to a
per-digit replay, causal image reconstruction, a future-data callback, or a
special seed table. Removal of an old executor and proof of refusal are useful
cleanup, but they are separate from powered-output acceptance.

### Current production boundary

Source carry, innovation transport, radial sections, event normalization,
modular signs under a supplied bound and compressed carry transduction are
separate obligations from unrestricted source-derived temporal closure. Passing
bounded production cases does not prove that every future packet stays in a
finite grammar. Current CLI and P0 disposition belongs to the release table.

The restricted clauses should be retained as proved building blocks. Their
assumptions must remain visible in code and documentation so a chamber theorem
is never relabeled as generic closure.

<a id="historical-carry-slab-owner-and-the-correct-temporal-acceptance-target"></a>
<a id="comparison-with-the-current-output-morphism-gates"></a>
<a id="complete-effect-squaring-gate"></a>
<a id="replacing-persistence-of-the-slab"></a>

## Carry-domain jumps and temporal reuse

A checked carry-domain jump summarizes the movement of carries through a
known block. Reusing a temporal action also requires the result to supply
the next admitted action. The earlier slab method established the former
for guarded requests. [Historical baseline and its limits](../archive/research/superseded-approaches.md#reverseadd-carry-slab-baseline)

<a id="cli-re-entry-measurement"></a>

## CLI construction-cost boundary

A reference that calls one spatial successor per temporal step does not
establish temporal powering, even when its final roots are small. Construction
work and demanded output work must be measured separately; retained size alone
is not a cost bound. Historical measurements of the pair-SLP reference do not
describe later production owners.

[Dated evidence](../sprints/week-of-2026-09-20/reverse-add.md#reverse-cli-re-entry-measurements).

## Primary literature and the remaining grammar theorem

Research review: 2026-09-20. These are external theorems, not additional
Isabelle results or evidence that the production cutover passes. An SLP is a
grammar representing one finite string; a small supplied SLP does not explain
how to construct the next temporal SLP cheaply.

| Primary paper | Applicable result | Integration boundary |
| --- | --- | --- |
| Bojańczyk–Lohrey, [Transducers on Compressed Strings, ICALP 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.170), Theorems 6 and 10 | Rational and regular string functions can be evaluated on SLP inputs with polynomial compressed construction. | Supports the fixed physical carry/output transducer on a supplied pair field, and reversal. It does not automatically cover synchronized mirror pairing or give a uniform bound for a binary-encoded number of iterations. |
| Ganardi, [Compression by Contracting Straight-Line Programs, ESA 2021](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2021.45) | A size-`g` SLP can be converted in linear time to an equivalent size-`O(g)` contracting SLP with constant-length rules; each subtree has logarithmic height in its represented length. | Candidate infrastructure for slicing and alignment in the [pair-SLP experiment](../../devtools/experiments/reverse_add/pair_slp_transducer.py). It controls navigation depth, not the number of newly created alignment pairs or temporal effects. |
| Gawrychowski et al., [Optimal Dynamic Strings, SODA 2018](https://arxiv.org/abs/1511.02612) | Locally consistent parsing supports efficient concatenation, splitting and string queries. Update guarantees use randomized constructions. | Useful if a reachable-source theorem first bounds the number of changing boundary neighborhoods. It neither supplies mirror zip nor proves that bound; deterministic/certified naming is a separate requirement. |
| Lifshits, [Processing Compressed Texts: A Tractability Border, 2007](https://logic.pdmi.ras.ru/~yura/papers/lifshits2007processing.pdf), Theorem 1 | Hamming distance between two independently supplied equal-length SLP strings is #P-complete. | Our inference: an unrestricted polynomial-time, polynomial-size pointwise zip constructor would allow counting unequal binary pairs by grammar dynamic programming. This is a barrier to a generic arbitrary-input zipper, **not** a counterexample to reachable 196 cylinders. |

### Source-specific integration contract

The next constructor should exploit the admitted reverse/add language rather
than generalize arbitrary compressed-string zip. The existing pair-SLP
experiment gives an exact spatial reference; it does not establish the
following proposed invariant:

1. **Aligned source grammar:** source pair fields admit a shared contracting
   parse under reflection, with explicitly parameterized boundary types.
2. **Successor closure:** carry normalization, the leading-one boundary and
   changed reflection extent preserve that language and its complete output
   effect. Physical carry still moves only LSD to MSD.
3. **Temporal transport:** boundary parameters, innovation and growth admit
   simultaneous substitution closed under squaring. Equal current output is
   insufficient to merge source occurrences.
4. **Construction bound:** count newly introduced alignment pairs and boundary
   effects, as well as their integer sizes. Balancing or a small final root
   cannot conceal a large construction history.

The checked modulo-32 live-age bound of fewer than 20 steps and growth degree
at most 15 limits each live radial contribution. It does **not** bound how many
new contributions or boundary types appear. Combining it with the forcing
alphabet is a candidate route to item 1, not a proof of finite closure.

No paper above supplies items 1–4 for this source language. Their role is to
provide spatial primitives and sharpen the exact source-specific theorem to
prove. The observed temporal node growth remains a release blocker.

## Local output quotient and temporal authority

The [decimal pair quotient review](../archive/reverse-add/DECIMAL_PAIR_QUOTIENT_RESEARCH.md)
specifies more than the three-element carry monoid. Its complete local output
contains the F5 phase and both binary channels, including the decomposition
`S = alpha + 5 beta + 10 nu`. The full-adder law supplies the local binary
output. Frobenius transport requires admitted growth counts, and F5 equality
alone does not identify the complete output. A successor substitution also
needs its supplied continuation profile.

A source-bound recursive range identity must preserve coordinate output,
complete channels, input and output extent, and chart transport. Its temporal
substitution must construct the admitted return with a justified cost bound.
The local digit operation is finite, but its correctness does not establish
generic D4/D8 temporal closure. The
[`Decimal_Publisher_Constructor`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Decimal_Publisher_Constructor.thy)
theorem has its own stated assumptions and does not establish recursive
occurrence substitution or first-use DAG bounds.

[Dated evidence](../sprints/week-of-2026-09-20/reverse-add.md#archived-output-quotient-audit-validation).

<a id="pullback-implementation-milestone-2026-09-21"></a>

## Simultaneous innovation pullback

`SymbolicInnovationArena.substitute_many` provides simultaneous primitive-atom
substitution through shared innovation roots. It is a prerequisite for complete
pullback, not a production constructor of the thirteen-channel temporal return.
A shared admitted environment must also transport predicates, growth and extent.
The [proof index](../proofs.md) separates the substitution specification from
executable-worklist and temporal-constructor refinement.

[Implementation and validation record](../sprints/week-of-2026-09-20/reverse-add.md#pullback-implementation-milestone-2026-09-21).

## F2 forcing elimination in the shared arithmetic

For an admitted block of at least four steps, homogeneous parity transport
vanishes and `F2_block = epsilon_out`. Output parity remains observable.
`source_four_step_no_growth`, `source_block_parity_forcing` and
`source_196_block_parity_forcing` in [`Reverse_Growth_Admission`](../../proofs/isabelle/families/reverse_add/ROOT) derive this
from the valid trajectory rather than a supplied growth itinerary.

The F2 affine owner discards earlier forcing only when the **later** linear
action is zero. Symbolic parity substitution prunes dead terms before traversal
and retains the surviving forcing's chart. Its output is equivalent modulo two,
not as exact decimal innovation. These rules do not construct future forcing,
refine the full Python worklist or close generic D4/D8 publication.

[Implementation and validation record](../sprints/week-of-2026-09-20/reverse-add.md#f2-forcing-elimination-in-the-shared-arithmetic).

## F5 operator reuse versus region-occurrence construction

For `r=sum d_j*5^j`, `F5SpatialTransport.apply` constructs the homogeneous
operator with `sum d_j` shift/add pairs and one scale. This is logarithmic in
`r` when callbacks build shared handles; callback cost and source-bound forcing
discovery remain separate. `compose_f5_forcing` composes admitted operands in
one chart, using integer lifts valid **only modulo five**.

A fixed arithmetic rule catalog does not bound the number of distinct region
occurrences. Point expansion through `transported_alpha` is not the factored
region constructor. Right-half growth must be independently source-derived;
it cannot be copied from the left half.

### Carry-free alphabet and output-residue threshold integration

The local alphabet is **95 = 19 pair symbols × 5 forcing values**. Incoming
carry is derived from the threshold field's prefix action at zero, so it is
not another independent symbol coordinate. `SourceCarryPorts` obtains a
second-layer threshold with `decimal_add_cocycle` from normalized F5/parity
output channels. Reflection uses extent `m+g`, and the leading digit has
channels `(1,1)`; physical carry remains LSD to MSD.

`output_crt_threshold_exact` and `normalized_output_crt_threshold_exact` in
[Reverse_Threshold_Cocycle](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Threshold_Cocycle.thy)
prove this local recovery. They assume normalized output residues; they do not
construct those residues for an arbitrary future term.

### Reachable operator catalog versus the source-only macro

Supplied-block squares through D512 validate the finite 95/25/20 carrier,
addition and scale catalogs. Historical 190-symbol reports included redundant
carry. Their orbit-backed right blocks and whole-word shift/add scans are
bounded references, not source-derived construction evidence. Finite D8192
catalog saturation likewise supplies no general recursive-occurrence bound.
The next right-half threshold/output grammar remains a construction obligation.

[Implementation and validation record](../sprints/week-of-2026-09-20/reverse-add.md#f5-operator-reuse-versus-region-occurrence-construction).

## Native source-only D4 squares

The earlier D4/D8 source-grammar construction and its temporal work scope are
recorded in the [dated research](../sprints/week-of-2026-09-20/reverse-add.md#native-source-only-d4-squares).

## Spatial residual bisimulation and repeated-work fixes

The spatial residual comparison and its limits are recorded in the
[dated research](../sprints/week-of-2026-09-20/reverse-add.md#spatial-residual-bisimulation-and-repeated-work-fixes).

## Construction scope

Generic temporal closure and its construction bound remain open.

[Implementation and validation record](../sprints/week-of-2026-09-20/reverse-add.md).

## Demand-specific forcing retention

Endpoint-only research requests omit unrequested historical affine forcing;
complete-action requests retain it. A complete result may satisfy an endpoint
demand, but an endpoint memo cannot authorize a complete action. This saves
action work while leaving primitive source discovery unchanged.

The recoding `(S mod 5,S mod 2,[S>9])` is injective for admitted pairs `0..18`,
but collides on 10 and 20 outside that domain. Nor does it determine successors
without context: seeds 111 and 191 have pair fields `(2,2,2)` and `(2,18,2)`,
sharing low pair 2, but next fields `(4,4,4)` and `(5,16,5)`. This refutes the
context-free recoding rule, not a complete source-bound cylinder.

[Implementation and validation record](../sprints/week-of-2026-09-20/reverse-add.md#demand-specific-forcing-retention).

## Q95 and complete finite-interface saturation

- **Implemented local interface:** `ReverseActiveOutputArena` now encodes
  `Q95 = 5*output_pair + F5_forcing`. The pair lies in `0..18`; forcing lies
  in `0..4`. Incoming carry is absent. The derived range action remains
  `CONST0 / ID / CONST1`, composed physically from LSD to MSD.
- **Construction:** Q95 decoding uses the Boolean owner's restoring binary
  division, seven input bits, rather than enlarging its 64-atom table limit.
  The old 43/5 primitive boundary domains are not flattened or enumerated.
- **Implemented composition:** `BitFunctionArena.complete_transform` publishes
  all next-interface functions and their common admission. Composition pulls
  all outputs, admission and retained consumers through one simultaneous
  substitution. The research cocycle owner uses this operation. Partiality
  remains observable even when a later output is constant.
- **Checked theorem:** `q95_decode`, `q95_range` and `q95_derived_carry` in
  [`Reverse_Factored_Channels`](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Factored_Channels.thy) concern local encoding and the carry projection.
  `saturated_interface_image_complete_outputs_and_admission` in
  `Reverse_196_Complete_Interface_Substitution` is extensional congruence for
  a supplied complete interface, not a constructor for a future source region.
- **Open temporal construction:** an admitted right-half recursive image,
  including its growth/reflection guards, still has to be constructed from
  the left image without primitive advances. The new Q95 spatial idempotence
  test is explicitly not the missing temporal D4/D8 test. Generic production
  refusal and positive cutover assertions remain unchanged.

### Three-cell temporal boundary candidate

- **Finite experiment:** the proposed `(q mod 4, r, left/right Q95 halo)`
  predicts the doubled clock in the supplied seed-196 sample. It does not
  determine the full doubled halo: D4 blocks at starts 77 and 86 share
  `(2,2,(21,25,26),(21,25,26))`, but their D8 third cells are 41 and 34.
  At D16, D32 and D64 all sampled full keys are singletons, so zero conflicts
  there supplies no repeated-key evidence.
- **Scope:** this disproves a standalone key-to-successor-halo table, not an
  occurrence-parameterized action. A shared transformer can correctly return
  different results from different recursive source occurrences. The complete
  recursive application and its construction bound remain to be established.
- **Checked local laws:** [`Reverse_Boundary_Germ_Local`](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Boundary_Germ_Local.thy) proves Q95/blank
  separation, exact threshold carry, equality at 9, edge reflection and
  symbol-complement carry conjugacy. Complementing a pair symbol does not
  supply a transformation of its F5 forcing. These results do not authorize
  erasing temporal program identity or independently quotienting F5 phases.

[Reproduction, precise witnesses and validation](../sprints/week-of-2026-09-20/shared.md#powered-boundary-germ-audit).

## Published-action reuse versus cold construction

Reusing an already published complete interface can avoid reconstruction on a
warm application. It does not establish the cold constructor's cost. A poison
test must distinguish publication from consumption; a supplied orbit likewise
does not establish source-derived temporal normalization. The dated integration
record owns patch comparisons and their measurements.

[Selective integration audit](../sprints/week-of-2026-09-27/shared.md#recursive-dyadic-report-integration).


### Completed-image observation contract

An exact terminal observer must derive its result from the admitted output
morphism. Validating an image before independently powering the original seed
does not establish that consumer refinement. Cold source discovery and retained
ownership must be charged separately from terminal emission. Concrete defects
in earlier observer candidates are recorded in the
[integration audit](../sprints/week-of-2026-09-27/reverse-add.md#september-30--all-level-terminal-observer-integration-audit),
not treated as current production failures here.

### Binary four-generation return

Write the generation from binary seed 22 as (4k+r), with (k\ge2),
(0\le r<4), and (t=2^k). Reading the full physical width gives the
following values. Leading zeroes in the reflected word contribute zero.

| Phase | Value | Binary reversal |
| --- | --- | --- |
| 0 | (48t^2-6t) | (24t-3) |
| 1 | (48t^2+18t-3) | (48t^2-30t+3) |
| 2 | (96t^2-12t) | (24t-3) |
| 3 | (96t^2+12t-3) | (96t^2-24t+3) |

In each row the sum is the next source. The fourth sum starts the first
row with twice the previous (t). The width is (2k+6+[r\ge2]).
Seed 22 enters at generation 8 with value 744. Seed 1 enters the same
family at generation 21 with value 48960 and (k=5). An arbitrary
source qualifies if its complete ordered binary runs match a phase word.
The finite run lengths determine a requested bit by its position.
Modular evaluation needs only (2^k\bmod m), including for even (m).

### Limits of the algebraic phase lift

The algebraic parameter alone does not certify the physical word. Solving
`P_r(t) = x` for algebraic `x` gives an algebraic parameter, so evaluating
the next polynomial (including the wrap at `2t`) preserves algebraicity.
Agreement with reverse-add needs a separate proof. At `t = 3`, phase 0 gives
`414`. Reversing its binary digits `110011110` gives `243`. The physical
successor is `657`, while the phase-1 polynomial gives `483`.

The finite and periodic conventions give independent counterexamples.

| Parameter | Binary source | Reversal | Actual sum | Phase-1 polynomial |
| --- | --- | --- | --- | --- |
| `1/4` | `1.1` (3/2) | 3/2 | 3 | 9/2 |
| `1/3` | `11.(01)` (10/3) | 8/3 | 6 | 25/3 |

At `t = sqrt(2)` and `t = (1 + sqrt(5))/2`, phase 0 gives respectively
`96 - 6 sqrt(2)` and `48 + 42t`, both irrational. The
[reversed-cut argument](#open-source-phase-boundary) applies in bases
two and three. Since the cuts are bounded and do not converge, they have
at least two distinct subsequential limits. A two-sided action would need
an independently authenticated backward coordinate and carry. These
examples leave open the possibility of a restricted two-sided domain.

The physical word theorem also depends on the radix. The admitted binary
phase-0 value `744` is ternary `1000120`. Its ternary reversal `210001`
equals `568`, so the ternary sum is `1312`, compared with `837` in binary.
The ternary sum retains seven digits. A carry across the leading boundary
would change that width.

### Packed binary and ternary rows

For general binary and ternary words, column sums generate a carry above
the radix-minus-one threshold and propagate a carry at equality.
For disjoint generate and propagate masks (G,E), put (A=G\lor E).
The incoming carry bits are the active part of
((A+G+\mathrm{inlet})\mathbin{\mathrm{xor}} A\mathbin{\mathrm{xor}}G).
Overflow supplies the next word inlet. This action processes one physical
generation across many columns at once.

For example, ternary `11000` and `11100` have the same two digits at
each end. The first step keeps both at five digits, giving `11011` and
`11211`. The second step gives `22022` and `100122`, respectively.
The carry through the middle determines which row grows. A ternary
temporal return needs to predict that carry and width at the next
action. The packed ternary path computes each physical step.
[Live source regression](../../tests/sequences/reverse_add/carry_boundary/test_ternary_successor_guard.py)

## Exact rational seeds

For a repeating fraction, take the limit of reversals cut after the preperiod
and a whole number of primitive periods. If the integer part has width `w`
(zero below one) and the repeating block `P` has width `L`, add
`b^w * reverse_L(P) / (b^L - 1)`. Leading zeros count toward `L`.
Compute the canonical expansion again after every step. For example,
`reverse-add --seed 8/7 --nth 2` follows `8/7 → 794/91 → 1224/91`.
Reversing the same finite approximation twice gives a different limit.

A terminating fraction keeps its minimal initial radix scale through the
integer steps. The same rule applies when a repeating source first terminates.
Step and state budgets apply to both paths.

For a reduced periodic source `p/q` in base `b`, with `gcd(b,q)=1`,
the backward source starts at a remainder fixed by the requested phase.
For a current remainder `r`, its checked predecessor `s` satisfies
`r = (b*s) mod q`, and its digit is `(b*s-r) div q`. At phase `t`, the
forward remainder `p*b^t mod q` and backward remainder `p*b^(-t) mod q`
have product congruent to `p^2 mod q`. The independent checker verifies
that source-phase invariant, every ordered predecessor and the final seam.
This permits a finite backward band without materializing a period. The ordinary endpoint still discovers and verifies
its first-return period and applies the canonical whole-period rule.

For one reverse-add tick, a fractional selected window combines forward and
backward digits column by column. A column sum of `b-1` carries its incoming
bit unchanged. The first non-neutral suffix column fixes that bit. If the
whole checked phase orbit is neutral, the canonical all-`b-1` suffix has carry
one. If the bounded lookahead cannot establish either case, the proposal
declines and the exact endpoint route remains authoritative. The direct
selected route applies only to the guarded proper, coprime rational source.
An irrational source would require an independently authenticated backward coordinate.

For a positive funded length `L`, the check `b^L mod q = 1` returns both
source remainders to their starting phases. A multiple of the period works.
To conclude that the carry is one from this return, every column in that
interval must also be neutral. For example, the two sums for decimal
`1/11` are both nine, so the sum is exactly one.

For two ticks, extend the source digits periodically with the first fractional
digit at index one. The raw sums `S_j = d_j + d_(1-j)` obey `S_j = S_(1-j)`.
When the first sum is strictly below one, the reflected digit at the second
tick therefore uses the same raw column as the forward digit. Its incoming
carry comes from the nearest decisive column on the opposite side. Two
ordered passes over the checked band locate those neighbors. Adding the
two normalized digits gives the next raw column, to which the same suffix
carry rule applies. An unresolved face or integer boundary sends the query
back to the exact endpoint calculation.

When `q` divides `b-1`, the single digit `d = p(b-1)/q` repeats. If `2d < b-1`,
the first sum remains proper and repeats `2d`. The next sum is `4d/(b-1)`,
so its fractional digit is `4d mod (b-1)`, including zero at an integer.
Checking one backward digit and its return to the starting remainder
suffices for this two-step projection.

### Two exact binary approximation phases

Let `x = 1 + f`, where `0 < f < 1`, and let `P_n = floor(2^n f)`.
Write `B = 2^n` and let `R_n` be the reversal of exactly `n` bits of
`P_n`, including leading zeroes. The following are two different, completely
specified periodic rational sources. Their backward coordinates come from
their own finite period words; no past is assigned to the irrational source.

For the **complement-mirror** period `P_n || (B-1-R_n)`, put
`D = B^2-1`, `w = B*P_n + B-1-R_n`, `f_n = w/D` and `x_n = 1+f_n`.
Reversing all `2n` bits of `w` gives `D-w`; hence the canonical repeating
fraction satisfies `R(f_n) = 1-f_n`. A repeated nonprimitive word gives the
same rational and the same reversed rational, so this statement also covers a
shorter primitive period. Since `0 < f_n < 1`, the first result has integer
width two, and the actual rational endpoint gives

`F(x_n) = 3-f_n = 4-x_n` and `F^2(x_n) = 3x_n`.

For the **zero-padded** period `P_n || 0^(n+1)`, put `D = 2B^2-1`,
`f_n = 2B*P_n/D` and `r_n = R_n/D`. The reversed period has value `r_n`.
Set `C = B*P_n + R_n`. Since `C <= B^2-1`, the exact first fractional sum is
`f_n + 2r_n = 2C/D < 1`; this is automatic, including when `P_n` is all ones.
Its `2n+1`-bit period is `P_n || R_n || 0`, whose reversal has value `C/D`.
For `P_n > 0`, the rational owner therefore gives

`F(x_n) = x_n + 2r_n` and `F^2(x_n) = 1 + 2f_n + 4r_n`.

When `P_n = 0`, this second construction is the integer `x_n = 1`, and its
actual fixed-marker step is `F(1) = 2`; the periodic formulas do not apply.
The complement construction remains a proper repeating fraction even for an
all-zero or all-one prefix. The two endpoint constructions retain their own
canonical phase and marker after every step; they are not finite truncation
claims.

Both `f_n` share the first `n` binary fractional digits of `f`, and converge
to `f`. Also `r_n <= (B-1)/(2B^2-1)`, so `r_n` tends to zero. Along the
complement sources, the first and second outputs tend to `4-x` and `3x`;
along the zero-padded sources, they tend to `x` and `2x-1`. For `x = sqrt(2)`
the second-output limits are `3 sqrt(2)` and `2 sqrt(2)-1`; for
`x = (1+sqrt(5))/2` they are `3(1+sqrt(5))/2` and `sqrt(5)`. Thus the
rational `F` and `F^2` have no continuous scalar extension at either value.
This conclusion does not assign a value to the currently unsupported scalar
irrational operation.

Complement symmetry is not generally a closed next-tick authority. With
`n=2` and `P_n=0`, the owner gives `6/5 -> 14/5 -> 18/5 -> 6`: the fractional
part `3/5` at the third input reverses to itself, not to `2/5`. With `n=1`
and `P_n=0`, it gives `4/3 -> 8/3 -> 4 -> 5`, where the second result is an
integer and the fixed-marker owner takes over. Any further iteration must
reissue the actual canonical period, width and carry.

[Exact rational-owner controls](../../tests/api/test_binary_real_approximants.py)
check all prefixes through width five, including both boundary cases and these
next-tick counterexamples. The convergence and non-extension conclusions above
follow from the displayed identities and bounds, not from the finite tests.

### Open source phase boundary

Exact rationals, including perfect roots, use the existing reverse-add route.
The [binary CLI](../cli.md) reads the two marked limits through tick two.
Unmarked irrational sources still need a source-linked reversal phase. For
fractional radix-`b` digits `d_n`, normalized reversed cuts obey
`r_n = (d_n + r_(n-1)) / b`. If all cuts converged, the integer digits
`d_n = b*r_n - r_(n-1)` would converge and thus eventually be constant,
making the source rational. A whole-period subsequence works for a repeating
rational; it does not specify an observation or phase for an irrational
source. The strict expected-failure diagnostic in
`tests/api/pi_reverse_add_obligation.py` is not an acceptance receipt.

### Carry across the periodic cut

For an integer part `I` and a proper repeating fractional word `W` of
width `L`, put `D=2^L−1`, `B=2^bit_length(I)`, and `W*=rev_L(W)`.
The ordinary periodic evaluator adds `B W*/D`. Euclidean division gives
`(h,W′)=divmod(W+B W*,D)` and `I′=I+h`. Because `D ≡ −1 mod 2^k` for
`k≤L`, the low `k` bits of `W′` equal those of `W+B W*+h`.
An integer endpoint leaves the periodic domain. In a limit of marked
sources, using this transition requires a stable whole width and carry,
or an explicit choice of side at the boundary. This identity alone
does not justify repeated powering.

### Third tick of the zero-padded sources

The original `P || 0^(n+1)` and the wider `P || 0^(n+2)` are distinct
periodic sources. For either source when the integer part is one, the third
output has the same *formula in that source's own* `f_n` and `r_n`; the
rational values themselves generally differ. More generally, let `I >= 1`,
`m = bit_length(I)`, `B = 2^m`, `A = 2^n`, and use the wider word
`P || 0^(n+m+1)`. Assume `n >= 1` and `0 < P < A`. Put
`D = 2*B*A^2-1`, `f = 2*B*A*P/D`, `r = rev_n(P)/D`,
`h = floor(2P/A)`, `Q = 2P-h*A`, and `C = 2^bit_length(I+h)`.
The three exact outputs are

`F(I+f) = I+f+B*r`, `F^2(I+f) = I+2f+2B*r`, and

`F^3(I+f) = F^2(I+f) + C*(h*(D+1)/(2D) + f/(2B) + rev_n(Q)/D)`.

The first fractional sum is below one. For the second, its fractional
numerator after removing `h` is `2B*(A*Q+rev_n(P))+h`, strictly between
zero and `D`: `Q` and `rev_n(P)` are each below `A`, and `h` is zero or
one. Its fixed-width word is `Q || rev_n(P) || 0^m || h`; reversing that
word yields precisely the parenthesized expression. Repeating a shorter
primitive word before reversal preserves the reversed rational, so reduction
does not change this cut. These checks establish the integer width `C` and
exclude a hidden carry at the second cut. `P=0` is instead an integer source,
which must use the integer owner.

For `I=1`, the original shorter padding has the same third-output formula
with its own `D=2A^2-1`, `f`, and `r`. Here `Q` is even, so its `n`-bit
word ends in zero. After removing `h`, the second fractional numerator is
`2*A*Q+4*rev_n(P)+h`: its `2n+1` bits are the first `n-1` bits of `Q`,
then the `n` bits of `rev_n(P)`, then `0 || h`. Reversal gives the same
parenthesized formula, without changing to the wider source. As `n` grows,
for a fixed non-dyadic `f`, `h=floor(2f)` eventually and the third outputs
of both source sequences tend to `I+2f+C/2*(h+f/B)`. For `sqrt(2)` this is
`2*sqrt(2)-1 + (sqrt(2)-1)/2`; for the golden ratio it is
`sqrt(5) + 2 + (sqrt(5)-1)/2`. These are limits of the marked rational
sources, not values of a scalar irrational reverse-add operation.

### Wider binary complement sources

For `x = I + f` with integer `I > 0` and `0 < f < 1`, set
`m = bit_length(I)`, `B = 2^m`, `s = B/2`, `d = I-s`,
`A = 2^n`, and `P = floor(A f)`. Let `k = n+m-1`,
`Q = d A + P`, `G = rev_k(Q)`, and `D = 2^(n+k)-1`. The subscript
on `rev` fixes the bit width, including leading zeroes. The proper
periodic source is `x_n = I + W/D`, with

`W = P 2^k + 2^k - 1 - G`.

Put `delta = 2(s-d-1-rev_(m-1)(d))`. For every proper source in this
construction, the exact rational owner gives

`F(x_n) = 2B - x_n + delta/D`.

For the next step use Euclidean division `(c,U) = divmod(D-W+delta,D)`
and `J = 2B-I-1+c`. If `U > 0`, the exact result is

`F²(x_n) = J + U/D + 2^bit_length(J) rev_(n+k)(U)/D`.

A nonprimitive period may be reduced before evaluation: reversing its full
repeated word gives the same fraction as reversing its first-return period.
If `U = 0`, the intermediate result is an integer and the separate integer
reverse-add owner applies. The formulas describe periodic rational sources;
they do not replace the distinct finite whole-word operation.

The correction has a source-bound, least-significant-bit-first interpretation.
Let `g = (x-s)/s`, whose first `k` bits form `Q`. Suppose a finite `t`-bit
prefix determines `q = G mod 2^t` and `0 <= q+delta < 2^t`. Then the carry
or borrow stops within those authenticated `t` bits, and for all longer
prefixes with the same source bits,

`rev_k(G+delta)/2^k - Q/2^k = (rev_t(q+delta)-rev_t(q))/2^t`.

This is a readout of the low-bit stream; it does not assert convergence of
`G/2^k`. Once the source prefix resolves the correction, the first result
tends to `2B-x`, and the second tends to `3x+2B c`, where `c` is the
right-hand side. The remaining reversed high part of the finite period has
weight tending to zero.

For `sqrt(5)`, the first two bits of `g` are `00`, `delta = 2`, and
`c = 1/4`, so the limits are `8-sqrt(5)` and `3 sqrt(5)+2`. For
`sqrt(10)`, the first four bits are `1001`, `delta = -2`, and `c = 5/16`,
so they are `8-sqrt(10)` and `3 sqrt(10)+5/2`. These source bits and the
finite carry are checked without floating-point arithmetic in the
[complement correction controls](../../tests/api/test_binary_real_approximants.py).
For a dyadic source, terminating zeroes and the alternative all-ones tail
must be distinguished: a carry or borrow may reach the entire finite word,
and an integer endpoint uses the integer owner. No arbitrary irrational
backward phase or automatic later-tick closure follows from these limits.

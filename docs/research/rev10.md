# Reflected decimal multiplication

## The operations and current results

A `2rev10` step writes a number's decimal digits backwards, removes any
leading zeros, and multiplies by two. For example, `120 → 21 → 42`.
`5rev10` uses the same reversal followed by multiplication by five, so
`120 → 21 → 105`. One physical tick performs both operations.
The OEIS commands `A036447` and `A045539` use seed 1 and reverse the result
of multiplication. Their adapters request one additional family tick and
divide by two or five, respectively, to publish that exact value.

For seed 1, a source-checked `2rev10` correction cycle answers admitted
residue queries up to 18 binary digits without constructing the requested
endpoint. The cycle has period 48 modulo `2^18` after its checked entry.
For example, tick `10^100+23` has residue `60412`. The fast readout
requires its source and resource guards. Other requests use the exact available
path. [Four-correction proof](../../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Dyadic_Readout.thy),
[readout implementation](../../src/number_compiler/sequences/double_reverse/dyadic_residue.py),
[CLI and literal controls](../../tests/sequences/double_reverse/test_dyadic_residue.py).

The experimental `5rev10` correction readout works backwards through
sourced two-tick updates. It tracks width changes when reversal removes
trailing zeros and asks for enough bits to perform the exact division.
Its admitted scope and fallback are described with the dated validation.
[Two-tick arithmetic proof](../../proofs/isabelle/families/five_reverse/five_reverse/Five_Reverse_Dyadic_Readout.thy) ·
[Bounded validation record](../sprints/week-of-2026-11-29/reversal-suffix.md#november-30-bounded-dyadic-correction-controls)

## Reading guide

- The examples above define one physical tick, including zero normalization.
- [Source-issued digit bands](#source-issued-digit-bands) explains when
  the digit and band queries can read straight from the starting word.
- [Selected physical width and weighted coefficients](#selected-physical-width-and-weighted-coefficients)
  explains observations that select ticks by their binary digits.
- [C0 pointed aperture](#periodic-c0-pointed-aperture) describes the checked
  seed-1 source and bounded digit readout. The 18-bit residue cycle has a
  separate source certificate and does not establish a 19-bit cycle.
- [Cyclic relative returns](#cyclic-relative-returns-for-reflected-multiplication)
  gives the digit-level derivation and the halo needed to apply it to a
  finite source. [Carry-sheet mathematics](#decimal-multiplication-carry-sheet)
  develops its arithmetic.

The source, halo, carry and width hypotheses accompany each result. See the
[reverse/add synthesis](reverse-add.md) for addition and
[current release gates](../release-status.md) for validation status.

## Source-issued digit bands

A source can contain a long strip where two ticks copy each digit from
its neighbor. In that part of the word, a request after 256 pairs can
read 256 columns farther into the starting strip. The whole interval
of inputs that can affect the requested digits must lie on the checked
strip. Its joins use the actual end digits on each side, so independently
chosen tiles need no common period.

For `2rev10`, the checked C0 boundary at the starting source determines
the future width and the units end's position in the starting chart.
That fixes the columns for ordinary digit and band requests. For
`5rev10`, the shortcut covers a checked nonzero uniform strip when
every possible alignment gives the same digits. The potential movement
includes reversal dropping a trailing zero. A nonuniform `5rev10`
strip still needs an exact physical alignment for this readout.
[Relative interval and physical-window theorems](../../proofs/isabelle/shared/arithmetic/carry_dynamics/Reflected_H_Cells.thy)
and [installed digit and band controls](../../tests/validation/reversal/test_installed_reflected_strip.py).

Full `2rev10` endpoints can also copy a certified interior tile before
the cone evaluator opens its children. The physical borders supply the
phase and growth. Each copied tile needs a complete translating source
halo, and the unresolved ends use the exact cone. A short source such as
seed 196 at tick 2,048 does not supply that initial long strip.
[Whole endpoint and successor controls](../../tests/sequences/double_reverse/test_translated_endpoint.py)

For `5rev10`, an admitted nonzero constant interior is represented by its
digit and length. Multiplying the reversed word by five changes the run
digit from $d$ to $(5d\bmod 10)+\lfloor d/2\rfloor$. Only the first
digit of the run needs the incoming fringe carry. The receiving digit
stays nonzero, so real leading-zero trim is confined to the computed
fringe. The automatic endpoint action uses this property on wide sources
with bounded fringes, a sufficient state-width budget, and at most 63
physical steps.
[Uniform run, receiving carry, and trim](../../proofs/isabelle/families/five_reverse/uniform_band/Five_Reverse_Uniform_Band.thy)

With `NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT=1`, `2rev10` can read the
two leading digits of a single defect inside a stationary packed strip.
The source composes the ordered ten-state carry maps and selects the
final response from the admitted inlet. Requests for the coupled wake,
a wider band or the whole word continue through the exact evaluator.
[Single-defect controls](../../tests/sequences/double_reverse/test_reflected_defect_source.py).

### Padded packet contacts and staircase cuts

In the padded, units-first drawing for `2rev10`, the digit packet `0792`
moves four columns in four ticks while `51666648` stays in place. A contact
turns the stationary packet into `514851485148` and sends the moving packet on
toward the next station. On a checked source with stations 258 columns
apart, the two approach gaps alternate, giving 65 and 66 four-tick blocks
between contacts. The band reader can jump directly to the requested
contact. A separate checked contact with `5148` grows repeated runs on
both sides of its changing middle.

The `5rev10` train uses `2970` as the mover and `84615` as the
station. A contact moves the station three columns and sends the mover
toward the next station. With spacing 259, the two admitted gaps again
alternate at 65 and 66 four-tick blocks. There is a separate check for
where the units digit lands, since dropping zeros during reversal can
shift it. On the checked left edge, six pairs advance that edge exactly
four columns in the padded drawing. The band reader checks that the
influence of the requested digits stays inside the source and that the
train cannot change that edge clock. Gaps of one or three columns can
produce extra movers and use the exact fallback.
[Five-reversal trim and contact controls](../../tests/sequences/five_reverse/test_padded_train.py)

Both families can also read where the leading edge of a ten-digit
staircase reaches a sequence of stations. Ahead of the moving edge, changes from
the staircase have yet to arrive, so the next two digits come from the
checked stationary source. Across a clear gap, the ten digits on the
edge reach a fixed response. The reader can skip the rest of that gap,
then pass the actual station digits into the action. Each station
receives the state left by the previous one. The guard requires at least
two stations separated by four or more clear columns and charges each
admitted station to the existing work budget. The input interval of the
requested band must lie inside the checked strip.
It covers the leading edge and the region ahead. The slower wake uses
the exact fallback.
[Installed station controls](../../tests/validation/reversal/test_installed_open_staircase.py)

A repeating ten-digit staircase also has bounded cyclic terminal cuts in
both families. Doubling and multiplying by five combine to multiply by
ten, which rotates a cyclic decimal word by one place. Reversal changes
the direction of rotation. After two ticks the five-reversal ring action
is the reflected inverse of the doubling action, so it uses the same
bounded terminal reader. In a physical `5rev10` query, a separate edge
check accounts for discarded zeros and locates the units digit. The
complete input cone of the band must stay inside the periodic source.
The open contact uses different boundary digits. At the
first staircase digit, for example, a left inlet of `33` produces `5`
where a cyclic inlet of `10` produces `2`. Arbitrary cyclic phases
still need a compact decoder.
[Contact and boundary controls](../../tests/sequences/double_reverse/test_padded_collision.py) ·
[Installed physical cuts](../../tests/validation/reversal/test_installed_open_staircase.py) ·
[Independent cycle check](../../tests/validation/reversal/staircase_cycle_oracle.cpp)

## Selected physical width and weighted coefficients

Selecting tick 0 of seed 1000 in `5rev10` measures the first width change.
The first step gives 5, so the change is −3 and its residue modulo nine is 6.
Selecting both ticks 0 and 1 includes the next step to 25, for net change −2.
In general, a tick is selected when it contains every required binary bit and
none of the forbidden bits. The width channel sums the signed changes.
The birth and shrink channels count their positive and negative parts separately.

For `2rev10`, the admitted C0 border fixes both the width response and
the next phase for either inward carry. The four-phase action can sum the
chosen ticks by phase after the bounded entry, without constructing later
rows. For seed 196, required mask 5 and forbidden mask 16 select births
with residue 3 through 4,096 ticks.
The paired `5rev10` readout derives the two widths from the actual trimmed
end and ordered leading-pair carry, with no intermediate row. It requires
the selection to exclude any later, uncertified ticks. The ordered seam
and the normalized physical width matter even when padded interiors agree.
Seeds 347001495410 and 347058935410 share the same four outer digits at both
ends and the same first six width changes. Only the second seed grows on
the seventh tick. Those equal padded borders cannot certify a later action.
[C0 width and composition theorem](../../proofs/isabelle/families/double_reverse/selected_width/Double_Reverse_Selected_Width.thy)
[Checked two-digit seam](../../proofs/isabelle/families/five_reverse/selected_pair/Five_Reverse_Selected_Pair.thy)
[Paired-width literal and seam controls](../../tests/sequences/five_reverse/test_selected_width.py)

The harmonic channel instead sums the weights
$z^{t-r+(x_t\bmod 9)}$ over the selected ticks in
$\mathbf F_2[z]/(z^6+z^3+1)$, where $r$ is the required-bit mask.
Reversal preserves the residue modulo nine. The physical gains modulo nine
are 2 for `2rev10` and `reverse-add`, and 5 for `5rev10`. Their unit
periods and the order-nine root give an 18-phase contraction of this
weighted coefficient. Ordinary digit projections still use the physical
source charts. [CLI examples](../cli.md) · [Literal polynomial controls](../../tests/api/test_reversal_phase.py)

## Cyclic relative returns for reflected multiplication

For a cyclic decimal word, let each digit triple test whether the two-tick
output equals its left, center or right input digit. Intersect the three
equality bits over the word. Concatenation needs only the two end digits
on each side of the join to check the crossing triples. Closing the word
adds the two wraparound triples, or one repeated triple for a singleton.

The center equality admits the uniform words on $0,3,6,9$. For the
nonconstant neighbor equalities, the table gives the blocks of the cyclic
language. Read a word up to rotation as a nonempty concatenation of blocks,
choosing $a,b\geq 0$ independently in each block.

| Multiplier | Output equals left input | Output equals right input |
| --- | --- | --- |
| 2 | $15\,3^a\,84\,6^b$ | $0\,3^a\,29\,6^b\,7$ |
| 5 | $51\,6^a\,48\,3^b$ | $07\,6^a\,92\,3^b$ |

Superscripts in the table repeat digits. The two-tick action shifts an
admitted word by one site, so a primitive nonconstant word of length $p$
first returns at even tick $2p$. An odd return would put the one-tick
image on the same rotation orbit. Reflection reverses the rotation, which
would make the two-tick image equal the original word. This contradicts
a one-site shift on that primitive word.

Digit equality includes the mixed carry terms. For example, reducing
digits modulo five accepts the proposed right shifts of both `02925` and
`00792`. Their actual two-tick cyclic images are `29700` for multiplier
two and `52920` for multiplier five. Transport to a finite decimal source
also requires its causal halo, physical carries, width changes and
normalized readout.

For doubling, let $F$ be the centered two-tick digit action and $w$ a
supplied nonempty cyclic word. Suppose every slot satisfies
$F^3(w)_i=w_{i+s}$. Translation commutes with the local stencil, so
$F^{3q+r}(w)_i=F^r(w)_{i+qs}$ for $q\geq0$ and $0\leq r<3$.
On a finite source the same readout holds when its entire radius-$3q+r$
halo agrees with the cyclic word about the requested center. Two moving
cuts require a checked halo and signed shift for each side. The period of
the supplied word need not be primitive.

## Periods conditioned on the two upstream ports

Let $F$ be the centered two-tick gate. In either extreme moving frame
the downstream digit $x$ evolves by $F(a,b,x)$ or $F(x,a,b)$. Fixing
the ordered pair $(a,b)$ gives a map on ten digits with at most two
outputs, for either multiplier. Composing a nonempty word of these
maps preserves that bound. If $G$ is the response to one full period
of the two authenticated input streams, then $G^4(x)=G^2(x)$.
Indeed, among $G(x),G^2(x),G^3(x)$ two values coincide. After at most
two input periods the downstream digit therefore returns in one or
two input periods at the same phase. The upstream streams must cover
the entire requested cone. On a coupled two-cell ring, multiplier two
takes $11\to44\to77\to11$ in centered ticks, and multiplier five
traverses the same cycle in reverse.

## Ordered support at a moving cut

Pair projection can enlarge the language of a physical halo. At cut 383
of the seed-1 four-step chart anchored at generation 8192, the two
adjacent pair supports at positions 388–390 (counted from the units end)
contain `12` and `22`. The corresponding triple support is
`{123, 320, 322}`. Joining the pairs alone would also admit `122`.
Restricting the seven-digit inlet to the admitted triples before taking
its ordered image excludes this spurious case at both centered subphases.

Sheet phase and inlet carry have different roles. For a three-sheet
response on the nonzero elements of GF(4), write a binary channel as
$X(u)=a+\operatorname{Tr}(bu)$ and take $u\mapsto\omega u$ on return.
The shifted channel $Y(\omega u)$ has trace coefficient $\omega d$
when $Y(u)=c+\operatorname{Tr}(du)$. An ordered cross-return
correlation uses $X(u)Y(\omega u)$, even when an unshifted channel has the
same period.

At cut 415 of the seed-1 chart, the 216-block lower return can carry two
distinct sheets. With 18 open columns, an all-zero inlet and an inlet
pulsed at blocks 376, 383, 384, 387 and 388 first disagree in a seam
carry at block 575. The next digit is 5 on the former and 7 on the
latter. The 19-column closure uses the specified lower drive and
moving chart. Extending it to a receiving source requires exact inlet,
width and both centered carry transports.

## Periodic C0 pointed aperture

For seed 1, the checked C0 entry is tick 9, width 5, phase 1. The width
events are `0011`, so for `d >= 0` the width at tick `9+d` is
`5 + 2*(d//4) + max(0, d%4-2)`. The one-rail issuer compares the two
same-parity anchor classes. Moving one anchor four ticks later adds two
physical digits and removes one required halo digit. The initial slack
therefore determines the earliest feasible anchor by division by three.
That issuer constructs a bounded literal prefix and then applies
the one-sided clipped physical recurrence.

The two ordered receiving responses give the digit for each fifth-cell
class. The selector can be omitted when the responses agree.
`rev10_equal_receiving_responses` certifies precisely that observation.
Continuation requires its own ordered outgoing seam. The seed-1 query at
tick 9967 returns digit 6 at LSD-first position 414 under the default
limits. The earlier finite observation and its installed controls
are recorded in the [integration sprint](../sprints/week-of-2026-11-15/november-20-performance-ports.md#periodic-c0-aperture-weighted-reset-bulk-and-sparse-carry).

At this cut, equal visible ends at the same phase can still lead to different
digits. For seed 1, ticks 9729 and 11457 match at both visible ends, but their
416th digit from the units end differs and changes the projected digit two
ticks later.
The bounded closure checks all ten exterior digits against the retained
ordered context. Under that stronger check, ticks 9967 and 11695 give the
same 415-digit ends and an exact width gain of 864. Their trailing ends agree
through 418 digits, short of the retained 434-digit context. [Boundary closure and counterexample tests](../../tests/validation/reversal/test_reflected_boundary_closure.py)

The default point issuer keeps at most 896 digit masks. It checks the nine
startup ticks, then applies 2489 ordered four-tick transfers and one quiet
pair in place. The full-width prefix ends at tick 1789. The remaining 8178
physical ticks advance a clipped frontier with unknown inward digits. At tick
9967 it can issue 448 exact units-first digits and width 4983.

A finite check uses 425 of those digits to close the 417-digit suffix
against every admissible inward digit. Every 576 ticks the suffix returns in
the same phase and width increases by 288. The compiler's source owner reuses
this receipt at those ticks before row or native execution. The widths at
ticks 10543, 11119, and 11695 are 5271, 5559, and 5847. The first two leading
415-digit projections differ from the one at entry, so this suffix receipt
cannot issue a leading or joined result.
[Independent suffix controls](../../tests/validation/reversal/test_suffix_return_miter.py)

The inward digit matters here only through whether it reaches five.
Checking representatives 0 and 5 covers every decimal digit on this
clipped transfer. Extending the slice by one can expose the actual
digit. The [finite return controls](../../tests/sequences/double_reverse/test_threshold_return.py)
also check 79 and 80 digits from tick 1282 with different return lengths
of 144 and 432 ticks, and 114 digits from tick 2623 with a 576-tick return.

For the reflected side, compare the successor digit with the prediction
made using a zero incoming carry. The difference modulo ten must be zero
or two. Half that difference must agree with the predecessor's threshold
bit. The [parent carry theorem](../../proofs/isabelle/families/double_reverse/selected_width/Double_Reverse_Reflected_Marker_Lift.thy)
uses the physical width change to choose the successor column.
It requires the authenticated predecessor and successor at that cut.
The early marker alone does not supply them. Shifting by 432 ticks changes
digit 324 from 7 to 9 at tick 10004, and shifting by 864 changes digit
414 from 5 to 7 at tick 10048.

### Two returns at cut 415

To read the leading end, look at the units end one tick later. Reversing
and doubling has put the original leading digits there. Dividing each
adjacent pair by two needs one extra digit for its parity. The
[joined reader](../../src/number_compiler/sequences/double_reverse/joined_cut_source.py)
therefore uses 416 digits from the following even tick to recover 415
leading digits at the requested odd tick.

Starting from seed 1, the even inlet at tick 8710 uses 434 digits. Its
416-digit projection closes every 1728 ticks under both exterior carry
classes. The odd inlet at 9967 uses 425 digits and closes its 417-digit
projection every 576 ticks. Each return includes the intermediate
two-tick projections. Reduce the two offsets separately and use the
original tick for width and growth. The preceding even projection
supplies the threshold bit for the [ordered carry check](../../src/number_compiler/sequences/double_reverse/parent_relative_rails.py).
At a zero offset, the cyclic predecessor is valid only after a complete
return. This is why the receiving clock matters even when digits coincide.

The default band route covers odd ticks from 9967. The
[installed controls](../../tests/validation/reversal/test_installed_cut415_odd_bands.py)
compare both ends with independent decimal evolution. The checks concern
the two protected ends only. Interior digits and other seeds retain their
own admission rules. A captured offset can be read directly. At a new
offset the [native reader](../../src/number_compiler/sequences/double_reverse/native_suffix_return.py)
and portable fallback use the same checked representative. The proof
that both exterior choices agree is what permits a zero exterior here.

With explicit larger limits, a completed source image supplies both adjacent
rails through its two directional reads. The joined 1728-tick evidence has
its own source and context checks.
[Installed source control](../../tests/validation/reversal/reflected_boundary_source_fixture.py)

## Beatty conjecture for strict lift multipliers

The [archived fixed-slope proposal](../archive/research/superseded-approaches.md#beatty-fixed-slope-proposal)
records the observed counterexamples.

## 2rev10 four-port successor and the mod-32 cut

For `2rev10`, the physical action is `2R`. The two-step action has four
incoming carry-port combinations. Concatenation transports the first carry
left to right and the second right to left. A repeated spatial
block uses binary action composition. Exact output also requires the source's
zero-suffix contraction, boundary births and output normalization. Spatial
REPEAT closure does not prove an all-depth temporal period.

The finite interior square uses a complete `4t`-digit halo. If `U_t`
returns the middle `2t` digits after `t` two-step updates, then for four equal
quarters `A,B,C,D`, put `u=U_s(AB)`, `v=U_s(BC)` and `w=U_s(CD)`. The
ordered result is `U_(2s)(ABCD)=U_s(uv) ++ U_s(vw)`. Source-issued growth
ports determine border births and phase. The
[`Double_Reverse_Spacetime_Carry_Square`](../../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Spacetime_Carry_Square.thy)
theory proves the finite-window law with its complete halo.

The base-`z` inverse modulo 32 specializes to source-selected doubling carries
and connects the two-pass row to the decimal stencil. The escaping carry term
remains in the finite-cut equation. A finite-quotient carry polynomial requires
the source seam and inlet word to determine subsequent digits. The refinement
is stated in
[`Double_Reverse_Group_Ring_Carry_Cut`](../../proofs/isabelle/families/double_reverse/temporal_core/Double_Reverse_Group_Ring_Carry_Cut.thy)
and
[`Double_Reverse_Group_Ring_Four_Port`](../../proofs/isabelle/families/double_reverse/temporal_core/Double_Reverse_Group_Ring_Four_Port.thy).

The two-bit outer port quotient uses canonical representatives `0/3` and
`0/5` for unshielded ports. A birth shields the corresponding port. Outer
admission requires the complete halo, odd-generation and pointed-source
conditions. Inner output digits retain their exact values.

The source-bound return period joins the border phase with the mod-99 and
mod-198 projections. One bounded mod-198 orbit supplies both residue lassos
without constructing the future digit word. Four physical ticks restore the
border phase and add two digits of width, so width drift is tracked separately.
The transient is an aligned upper bound in physical ticks, while the period is
exact for this projection. Residue values and lasso data are separate
observations, each limited to the admitted projection.

## Reflected multipliers and packed two-step actions

For `T_m(x)=m*reverse10(x)` with `m` equal to 2 or 5, a padded base-100
carry sheet represents finite dyadic segments. Its inlet includes the source
digits and its complete halo. Each stage normalizes the preceding word before
the next stage is applied. The
[`Double_Reverse_Reflected_SLP_Endpoint`](../../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Reflected_SLP_Endpoint.thy)
theory proves exact numerical endpoints for odd and even physical clocks,
including the two multipliers' different even inlets. The theorem preserves
padding equivalence and requires the stated decimal source assumptions. It
does not establish an unrestricted future period or a complexity bound.

For multiplier 5, encode least-significant-first decimal digits as nibbles in
`P`. Let `L` have one low bit in each nibble and set `U=14L`. The packed
ordinary product and reflected digit action are

```text
M(P) = 5*(P & L) + 8*(P & U)
E(P) = ((P & U) >> 1) + 80*(P & L)
```

Apply `M` to `E(P)` after removing its low zero nibbles. Decoding the
resulting word gives exactly two physical `5rev10` steps. This normalization
accounts for width changes caused by trailing zeros at the seam. The
[`Five_Reverse_Packed_Word_Consumer`](../../proofs/isabelle/families/five_reverse/five_reverse/Five_Reverse_Packed_Word_Consumer.thy)
theory establishes the word and first-refusal laws for valid packed decimal
digits.

## Threshold masks, glyphs and finite spatial seams

For the double-reverse recurrence `T(X)=2*reverse10(X)`, let `C`
be the decimal threshold mask of a canonical whole source: its digit at each
position is `[digit>=5]`. With nonzero source units, the four-port carry law
gives `T²(X)=4X-198*(C div 10)` when the units are below five, and
`T²(X)=40X-198*C` otherwise. The quotient branch needs the preceding
threshold bit to reconstruct its units digit; `C mod 70` alone does not supply
that bit. Zero-ending words require width-normalizing treatment. Applying
these equations to a spatial subinterval requires its actual exterior seam;
the subinterval residue is insufficient.

Digitwise doubling as decimal glyphs is a different morphism from normalized
multiplication: the glyph for six is `12`. Reflecting the source before that
morphism leaves this glyph `12`, whereas reflecting the glyph gives `21`.
Its length phase therefore includes the threshold count. A copy-count period
of a supplied spatial band is not a physical recurrence period. For a fixed
nonempty band, each mod-seven copy sum has ratio of order dividing six.
Its geometric sum repeats after six copies when the ratio differs from one,
or after seven copies when it equals one. Thus 42 is a common positive-copy
period for the joined word, threshold and glyph projections; the exact word
length still grows. This is a finite spatial algebra law, not a source-period
certificate. A strict-interior stencil needs its real exterior halo before
it can predict an embedded band's boundary outputs. These factors do not establish a
source-reachable all-future twisted return.

The bank-stencil refinement can be expressed without a second physical tape.
For a nonempty MSB-first band `W`, let `core(W)` emit only stencil cells whose
two neighbors lie inside `W`. For nonempty adjacent bands `U,V`, concatenate
`core(U)`, the cell `F(U[-2],U[-1],V[0])` when `len(U)>=2`, the cell
`F(U[-1],V[0],V[1])` when `len(V)>=2`, and `core(V)`, in that order.
This local seam law is associative. For `len(B)>=2` and positive `r`, it gives
`core(B^r)=core(B)*(seam(B,B)*core(B))^(r-1)`. Exterior digits, width birth
and leading-zero normalization remain separate source-bound obligations.
In the truncated Pascal ring over F11 through order `j`, choose the least
`e` with `11^e>j`. The substitution `z=-1-u` has multiplicative period
dividing `2*11^e`; eleven such cycles annihilate the additive copy sum.
Together with the mod-seven factors this gives the spatial-copy bound
`42*11^(e+1)`. Neither that bound nor the interior seam law authorizes an
all-future temporal return or a global mod-99/198 clock identification.

## Effective seam programs and finite period evidence

For `2rev10`, an effective seam gate records the phase and the two emitted
boundary digits. Inlets with the same gate produce the same retained bank
successor under the admitted stencil. A finite repeated gate program can
therefore have a conditional lasso on `(bank state, program position)`.
Powering that lasso proves behavior for the supplied program, not that the
original source supplies that program indefinitely. Independent source blocks
must still validate their bank states and gates. A matching finite window is
not an eventual-period certificate for the next inward layer.

The four-step affine coefficient 160 also does not establish a rotation of
the normalized mantissa: `168` reaches `16188` in four physical `2R` steps.
After the two-digit width shift, the ratio is `1349/1400`, rather than `8/5`
or its wrapped value `4/25`. The innovation correction must be retained.

## Centered harmonic projections

On the admitted four-physical-step `2rev10` growth sector `(1,0,0,1)`, the
right centered digit has the forced recurrence
`c' = 16*c + f (mod 10)`. For a finite issued interval of `k` blocks, its
weighted forcing is `c_end - 16^k*c_start (mod 10)`. Modulo five, the forcing
sum telescopes to `c_end-c_start`; modulo two, the last forcing equals
`c_end`. Both conditions are required for a digit return. Mod-five
cancellation alone does not establish an exact return.

Let `a` be the leading `ceil(w/2)` decimal digits and `b` the reversed trailing
`ceil(w/2)` digits. For `w=2h`, `a-b=(-1)^h X (mod 11)`; for `w=2h+1`, the
halves overlap at `c` and `a+b=c+(-1)^h X (mod 11)`. These are projections of
the existing whole-word clock and pointed center, not independent clocks or
half-word scans.

## Decimal multiplication carry sheet

For a reflected multiplier $m$ equal to 2 or 5, put $q=10/m$. In
multiplication-input order, digit $d$ with inlet $0\le c<m$ emits
$m(d\bmod q)+c$ and leaves carry $\lfloor d/q\rfloor$. The last digit
of any nonempty tile therefore fixes its exit carry. In a repeated tile the
first copy consumes the incoming seam. Every subsequent copy consumes the
exit of the preceding copy. Reading the other end of a word changes the input
order. Physical zero trimming occurs before the final multiplication, which
may itself produce a trailing zero.

## Physical rail and height boundaries

The six finite RUP sources cover 12/108, 37/188, 97/157, 97/158,
196/151 and 196/152. Their commitment signs and clause order are checked;
source-table equality and decoded inclusion do not by themselves identify a
physical window. The reconstructed source trace and two laps are bounded
chronological work. Extending the conclusion to every lap requires the
physical phase, feedback and both possible exterior inlet transitions.

For 196/151 the guard fixes all 150 leading digits at ticks 3005 and 3389.
The physical prefix driver therefore returns every 384 ticks. Its lap
endpoint windows lie in the decoded anchor rows. The first two coupled
steps admit both exterior bits, but do not establish all intermediate bucket
images or equality of phase covers. For 196/152, the independently checked
768-tick physical return and overlap lift place all thirteen five-digit
windows in their anchor rows at each lap. At every positive lap the
[physical return lift](../../proofs/isabelle/families/double_reverse/seed196_anchor_lift/Double_Reverse_Seed196_Anchor_Lift.thy)
places those windows in the narrower decoded return rows. The four-digit
projections contract into the first lap's cover, and overlap completeness
recovers each five-digit window. This inclusion does not establish equality
of all intermediate phase covers. Seed 12 has ten ordered windows at every
576-tick lap from tick 1576. Seed 37's tick-3181 entry covers its 17 windows;
its full lap and trace equivalence remain open.

The four height witnesses share a scale and bracket. The quotient
`Z_i = (2^i * T) div 1000` uses `T = floor(sqrt(2) * 10^1002)`. A bounded
remainder certifies the quotient independently of the digit mask.
Each of four 999-digit masks has
its own nine-digit block checks in four shards; the leading-zero counts are
6, 0, 0 and 3. The 36 matrix coefficients and their Gram and determinant
obligations remain distinct.

The padded two-step output `8*sqrt(2) - 198*height_mask 1` is irrational.
The proof covers the alternate all-nines representation.
The ordinary continued fraction has a positive fractional remainder at every
step, hence does not terminate. Equal coefficient tails give
equal complete quotients. A repeated positive-index quotient
implies a nonzero integer quadratic relation.
These facts do not establish non-eventual periodicity or exclude membership
in ℚ(√2). The Y1 bound excludes only relations whose coefficients have
absolute value at most `10^332`. An aperiodic-mask existence result does not
identify mask 1, and the five-mask equivalence retains a conjectural premise.
The Mahler coefficient machinery has no source theorem binding it to this
ordinary continued fraction.

[Weekly verification record](../sprints/week-of-2026-12-20/release-carry.md)
lists the rail, height and continued-fraction checks.

## Finite five-reverse clearance

Read digits from units upwards. Suppose the source starts with `512966670`
followed by at least `2T + 1` threes. Each pair of physical steps consumes
two clear cells. The last three keeps the proved prefix from disappearing
when high zeros are trimmed. At pair `t ≤ T`, divide `t` by six. The
remainder selects the edge phase and the quotient counts complete copies
of `32966670` after that edge. The
[ordered wake theorem](../../proofs/isabelle/families/five_reverse/physical_interior_readout/Five_Reverse_Ordered_Wake.thy)
also gives the intermediate carry digits at legal interior cuts. The width
change is two minus the two physical trims. The second trim depends on the
opposite face of the actual word.

For example, append 23, 24 or 25 threes and then `111` to that initial edge.
All three sources have the same first 17 digits after six pairs. After
twelve pairs the 25th digit is respectively 5, 0 and 0. Only the last
source has the required 25 clear cells. Matching one endpoint does not
supply the missing clearance for another wrap.

The five-reverse width observer remains a one-shot source-bound admission.
Equal width effects for 2580003 and 2580004 have clearances 4 and 3. The
source 25801 reaches 31225, where its fourth digit 2 supplies parity 0; a
fresh source-owned one-shot guard admits the next prefix 280. This does not
authorize indefinite repetition. The 2800503360 and 2800509360
sources also share the retained head and low port while producing different
next heads. These controls prevent a width-only repeat claim.

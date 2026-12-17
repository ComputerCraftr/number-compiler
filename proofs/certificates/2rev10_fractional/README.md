# Fractional 2rev10: exact two-tick stencil and rational cut certificate

This is the original physical order (T=D R): reverse the marked decimal
word, then double in its current ordinary carry direction. Keep the radix
marker as part of the state. For a right-infinite input use the original
frame, with indices increasing toward the fractional side and digit 1 at
tenths. Write (B=R D R). One paired step is (D B), not (B D) or (4x).

For a digit (d) and incoming carry `c ∈ {0,1}`,
`2d + c ≥ 10` iff `d ≥ 5`. Therefore B's output at j is
`2(d_j mod 5) + [d_{j-1} ≥ 5]`, with ordinary D using (j+1) instead.
Their composition is a radius-one rule; the included unpinned LRAT miter
checks its fusion on all 1,000 input neighborhoods. The direct carry clause
table and the fused formula are encoded separately.

A finite seed needs an additional endpoint convention, not a zero-padded
application of the infinite-word rule. Under the fixed-scale contract
((x=m/10^s) at the canonical shortest scale (s)), the even result is
(T^{2t}(m)/10^s) using the existing finite-integer T. Retain s across
iterations, including when a later numerator has trailing zeros. The
finite integer pass appends its terminal carry; relative to the raw right
carry serial output this can move the radix marker. No terminal carry
exists on a genuinely right-infinite input. This finite contract is stated
here for clarity, not part of the LRAT certificate.

## A rational period proof with a source-bound cut

For seed 1/7 the exact long-division remainders cycle at zero preperiod,
giving fractional motif 142857. The numerator identity
(7 × 142857=10^6-1) independently binds the word to 1/7. The LRAT
certificate forces the entire six-slot bulk recurrence and its closure:
13 paired steps is primitive (26 physical ticks, at even-tick sampling).

**Boundary argument:** At paired time t and fixed-frame digit j, the seed
cone is contained in [j-t,j+t]. If j-t>=1 the cone lies wholly within the
authenticated repeating tail. Thus the periodic ring readout is exact
for such source coordinates. This proves the moving fractional cut
j(t)=1+t for **all** t, not just the two cycles used as an independent
replay control. It emits the same word every 78 paired steps (a common
multiple of the 13 time phases and six spatial phases). Offsets 39, 26,
and 6 each fail at the first digit (1 vs 8, 2, and 2, respectively).
These maximal-divisor checks prove primitive period 78 in paired-step
indices, or 156 in physical ticks at stride two.

The fixed tenths cut does not inherit the bulk claim: already at t=1,
the exact tenths digit is 5 and the uncorrected periodic-ring digit is 7.
The bulk proof makes no claim about temporal periodicity at a fixed radix cut.

For a general rational source, exact long division has a finite preperiod
followed by a finite cycle (or terminates). Away from the preperiod the
same cone argument applies and the spatial period divides the initial
cycle length. On a pure cyclic word, both D and B are permutations:
from output y, recover d_j as floor(y_j/2) plus 5 times the parity of
the neighbor's output opposite that pass's upstream direction. Hence
the word's bulk has a temporal cycle, but its primitive period needs a
separate check and says nothing by itself about a fixed cut's return.

## Algebraic digits

The same local proof permits finite exact windows for a supported algebraic
source. For example, the checker authenticates each needed digit of sqrt(2)
by an integer-square-root inequality; one physical pair returns
5.6568520712941623... to the stated precision. Exact local inverse rules
also imply that B cannot send an aperiodic right tail to an eventually
periodic right tail (the inverse preserves eventual periodicity), so
an irrational source under this infinite branch never creates a finite
terminal digit for the shift. Neither fact proves temporal periodicity
at a fixed cut, and the bundle is not an evaluator of unrestricted real
numbers given as opaque inputs.

Run `sh check.sh /path/to/2rev10-fractional-stencil-and-rational-period.zip` with Python 3.10+ and a C compiler. The checked CNF and
LRAT are regenerated from source. Seed binding and cone geometry are
the arithmetic bridge outside lrat-check; the SAT checker proves local
composition equivalence, the phase-digit table and the bulk return.

## A fixed-cut theorem for a terminating rational seed

This is an exact radix-conjugacy corollary of the prior **integer cut-662**
certificate, not a new LRAT unroll and not a statement about repeating 1/7.
Use the canonical seed (10^{-662}), so the fixed scale is (s=662)
and the initial numerator is (m=1). At each even physical tick the
normalization is exactly (10^{-662}) times the integer seed-1 orbit.
For one-based units depth (c), the exponent in the real readout is
(c-1-s); setting (c=s=662) gives the tenths digit. The earlier
cut-662 guard proves (+1728) repetition at every tick from 16445.
Restricting to even ticks gives a tenths period of 864 paired steps
starting at physical tick 16446 (pair index 8223). Its two maximal
proper divisors in paired steps, 432 and 288, fail at the even tick
16448 because the certified readouts are 8, 2, and 4 at phase
offsets 0, 864, and 576 physical ticks. The negative even witness at
16444 (+1728 gives 9→7) makes the even-sampled entry sharp. The bundled
literal C replay rechecks those bindings independently but does not
replace the separate cut-662 all-future LRAT guard.

More generally the same transfer applies for any fixed (s) whose
canonical numerator is 1, to each even-read cut proven for the integer
seed 1, with radix coordinate (j=s-c+1). Never apply this transfer to
a repeating rational or reuse a certified odd-only read as an even read.

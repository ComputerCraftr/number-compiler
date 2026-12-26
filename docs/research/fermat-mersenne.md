# Fermat and Mersenne square actions and terminal certificates

## The numbers and current results

Fermat numbers have the form `F_n = 2^(2^n)+1`, so `F_2 = 17`.
Mersenne numbers have the form `M_p = 2^p-1`, so `M_5 = 31`.
Number Compiler can request a term, a primality result, or a separately
budgeted factor observation. In `mersenne --nth 5`, the index is the
exponent `5`, so the value is `31`. The OEIS command `A000225` also accepts
exponent zero, whose value is `0`.

The checked signed rotation proves `F_4 = 65,537` prime. A source anchor
from Isabelle identifies `3^(2^11)` with `2^19` modulo `F_4`. The powers of
2 repeat every 32 positions with a sign change after 16. Four squarings
double the position four times and land at position 16, which represents
`-1` and satisfies the Pépin criterion. The installed proof receipt supplies
the source anchor without runtime replay.
[`Fermat_Four_Signed_Rotation.thy`](../../proofs/isabelle/integration/etale/etale/Fermat_Four_Signed_Rotation.thy).

A checked modular relation proves `F_6` composite. It combines a set of
multiplicative equations into one test involving 9 divided by 5. If the
number were prime, the relation would make `1` equal to `−1` in its
remainder arithmetic. A factor request is a separate operation.
The candidate-derived compact terminal construction remains open for the
general family. An unavailable classification reports `unknown`.
[Checked composite theorem](../../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy)

## Reading guide

- The examples above define the indexed numbers. [Production gate](#production-gate)
  explains the available and unresolved terminal requests.
- [Checked arithmetic](#checked-arithmetic) links the square actions and
  conditional terminal theorems to their proof sources.
- [Known invalid shortcuts](#known-invalid-shortcuts) gives small
  counterexamples that distinguish a supplied residue from a
  candidate-derived certificate.

Fermat's square observation is sign-sensitive, while the Mersenne observer
has its own ring and terminal test. The relevant hypotheses appear with each
result. [Current release gates](../release-status.md) own validation status.

## Checked arithmetic

The maintained implementation contract is in
[arithmetic square tiles](../architecture/arithmetic-square-tiles.md).
[`Special_Factor_Progressions.thy`](../../proofs/isabelle/integration/etale/etale/Special_Factor_Progressions.thy)
proves the prime-factor progression restrictions for admitted Fermat and
Mersenne candidates. These restrict possible factors; they are not a primality
decision procedure.

[`Primary_Carry_Jet.thy`](../../proofs/isabelle/integration/etale/etale/Primary_Carry_Jet.thy)
proves mod-16 reduction, recovery/defect inverses, shift composition, and the
carry-normalization coefficient identity. A carry jet derived from a supplied
root does not construct that root from the candidate.

[`Transverse_Frobenius_Holonomy.thy`](../../proofs/isabelle/integration/etale/etale/Transverse_Frobenius_Holonomy.thy)
proves indexed transverse unit criteria and Fermat/Mersenne prime-bit theorems
under the stated family progression and product construction. It also proves a
nonunit slot can yield an annihilator or factor. The theorem does not compactly
compute the indexed product.

[`Special_Frobenius_Defect_Bridge.thy`](../../proofs/isabelle/integration/etale/etale/Special_Frobenius_Defect_Bridge.thy)
connects terminal defects and gcd criteria and proves that a proper terminal gcd
prints a factor. This is conditional on obtaining the terminal defect.

## Known invalid shortcuts

[`Runtime_Cylinder_Refinement.thy`](../../proofs/isabelle/integration/etale/etale/Runtime_Cylinder_Refinement.thy)
records three explicit boundaries: a zero root does not decide M11, the M11
Frobenius coordinates need not be roots, and nonzero F5 coefficients need not
split. The dedicated
[`Mersenne_Zero_Key_Counterexample.thy`](../../proofs/isabelle/integration/etale/etale/Mersenne_Zero_Key_Counterexample.thy)
shows the normalized zero key is not a universal prime/composite classifier.
These witnesses reject the named shortcut, not the indexed holonomy criterion.

Five-bit folded-square, radix-64 mirror, and deck measurements are bounded
research observations. Class counts or a supplied compatible residue do not
authorize the candidate's terminal bit.

For a finite Fermat-width ring, put `W=2^n` and `M=2^W+1`. If an admitted
source has canonical residue `s` modulo `M`, the ordinary-tripling action
after `h` ticks has residue `r=3^h*s mod M`. Its quotient bits through
precision `b` can be obtained from the unique `v` with
`v=3^h*s mod (M*2^b)` and `0<=v<M*2^b`: Euclidean division gives
`v=M*q+r` with `0<=q<2^b`. This is a quotient relative to the canonical
source residue. The signed correction at the first binary seam uses
`2^W=-1 mod M`.

The source-conditioned endpoint and quotient are established by
[`Fermat_Source_Matrix_Refinement`](../../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Fermat_Source_Matrix_Refinement.thy)
under its stated assumptions. This finite tripling observation has no
primality authority. Its admitted bounds and measurements are in the
[integration record](../sprints/week-of-2026-11-15/november-20-performance-ports.md).

## Production gate

`F_4` uses the exact source anchor and signed position from its registered
proof receipt. A separately checked arithmetic fallback records its 11
source squarings as construction work before applying the signed rotation.
The live `F_6` consumer checks a projected nine-bit character relation. In
the hypothetical prime ring, the weighted equations reduce to
`0 = 256 mod 512`. The verifier checks their contracted multiplicative
identity with a supplied root. It has no need to determine the separate
orders of 3 and 5. `F_5` has a checked proper factor, 641, and an independent
eight-bit character receipt. The base-3 annihilator remains independent
fallback evidence for `F_6`.
[Joint proof](../../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy) ·
[Annihilator proof](../../proofs/isabelle/integration/etale/etale/Fermat_Annihilator_Composite.thy)

For `M_11 = 2047`, the compiler checks equations for pairs of integers
`a + b u`, with `u² = 3`. The norm multiplies a pair by its conjugate,
so `a + b u` and `a − b u` give `a² − 3b²`. After checking that this
number is invertible modulo 2047, the verifier can divide the pair by
its conjugate to get an element of norm one. If 2047 were prime, these
elements would have a power-of-two clock. The checked relations force
the same clock coordinate to be both 0 and 2 modulo 4. This proves
compositeness and leaves a separate factor request available.
[M11 proof](../../proofs/isabelle/integration/etale/mersenne_character/Mersenne_Eleven_Character.thy)

`M_13 = 8191` is prime. A prime divisor would be 1 modulo 26. The three
possible divisors up to the square root are 27, 53 and 79, and direct
remainder checks exclude each. The source-bound certificate checks the
complete list and the exact remainders before publishing the decision.
[M13 proof](../../proofs/isabelle/integration/etale/etale/Mersenne_Thirteen_Progression.thy)

The bounded polynomial quotient builds its source by dividing binary
polynomials. In this division, two equal terms cancel by XOR. The inverse of
each admitted trinomial repeats every 7 or 21 bits, so the compiler can issue
the signed numerator and its reflection or sum from short motifs. At `F_12`,
the norm of a sum of two generated cubics gives 114689. For Mersenne
candidates the quotient keeps the complete geometric sum, then checks each
leading coefficient during fraction-free division for a proper factor. The
factor certificate concerns the integer candidate. Its conjugate roots and
the physical XOR predecessor word are distinct coordinates.
[Checked quotient laws](../../proofs/isabelle/integration/etale/factored_quotient/Special_Factored_Quotient.thy)

The supplied-fold API asks for an exact span of output bits and carries.
It checks the original coefficient source and reads the carry entering
the first column. Each column then emits its bit and passes the next
carry forward. In a Mersenne fold the outgoing carry equals the inlet.
In a Fermat fold it equals the negative inlet, and the exceptional
minus-one digit appears at the first column.
[Supplied-fold projection](../../src/number_compiler/sequences/power_numbers/signed_fold.py) · [Signed carry law](../../src/number_compiler/arithmetic/carry/signed_weighted_carry.py)

The Python method `power_stable_unwrapped_radix_port` returns a constant
six-bit output over a guarded interval. The Fermat source is 1 modulo 64
from level four. The Mersenne source is 2 modulo 64 from level two. For
example, the Mersenne low square starts with the coefficients `−2, 0, 1`.
The first two columns each pass a carry of −1. The interval must stay
below the candidate's wrap boundary throughout.
[Stationary radix owner](../../src/number_compiler/sequences/power_numbers/source_matrix.py)

The bounded Fermat tripling matrix starts from a checked power of 3 modulo
the candidate. It multiplies the source by 3 for the requested number of
ticks, then reports the canonical endpoint and low bits of the quotient.
The receipt covers indices 0–8. At other source levels an exact carry lift
still needs its own evidence. For `F_7`, the scaled `G` defect has the same
five-bit coefficients at levels 6 and 7, while the corresponding wrapped
residues have low bits 8 and 14. This difference affects the carry at a cut.
[Checked roots](../../proofs/isabelle/integration/etale/tripling_roots/Fermat_Tripling_Roots.thy) · [Literal counterexample](../../tests/sequences/power_numbers/test_fermat_joint_character.py)

A general compact evaluator still needs candidate-derived, source-clock-bound
transverse information, equality to the indexed criterion, and a construction
bound that avoids enumerating the whole progression window. When an applicable
certificate is unavailable, primality remains `unknown`. A separately
checked proper divisor can prove compositeness. A factor search that finds no
split leaves the primality result as it was. Full modular Pépin and
Lucas–Lehmer loops remain research oracles.

The reconstructive [integral witness reference](../../devtools/experiments/power_numbers/fermat_integral_ideal_reference.py)
lives in development tooling. Its bounded binomial fold and signed carry
cochain are useful independent research checks, but are no longer a production
`FermatNumberSpec` method. The reference's 65,536-term budget admits F4's 32,769
coefficients and rejects F5 before constructing its source. It does not establish
a compact arbitrary-index constructor or close the production gate above.

The explicit [factor-search reference](../../devtools/experiments/power_numbers/special_factor_reference.py)
also lives in development tooling. Its modular divisibility witnesses and finite
factor-slot searches are not production primality fallbacks. Bounded radix
observations remain available as explicitly demanded source information.

The NC12 source/fold audits distinguish a compressed source from a compressed
primality computation. A four-node ternary grammar for `3^(2^t)` still needs
`t` candidate-modulus action squares when its repeat is evaluated by generic
modular composition. That reference is not a production fallback. Likewise,
fixed low-radix ports at levels 15 and 75 can coincide while their remainders
modulo 65,537 are respectively -1 and 1. A local pivot, Walsh or radial observer
cannot supply the missing global signed-order character by itself.

`GuardedBinarySource` admits and copies a supplied binary SLP once. Guarded
uniform interval toggles update its Fermat fold with signed endpoint terms;
the fold and tripling observation use the shared iterative SLP traversal.
Neither the input grammar nor a caller-supplied pivot label certifies that the
word is `3^(2^t)`. The tripling residue is a separate observation, not an SLP
action with the original word's length.

`FermatNumberSpec.demand_dyadic_pivot_moore` exposes bounded fixed-offset
ports of the normalized unit `u_t=(3^(2^t)-1)/2^(t+2)`, for `t>=1`.
The exact recurrence `u_(t+1)=u_t+2^(t+1)*u_t^2` makes low fixed windows
stationary; large occurrence levels therefore do not require a level-sized
loop. Moving windows retain an explicit precision bound. Observer identities
include the selected offsets, and the external level remains occurrence data.
These ports do not replace the unresolved global source-to-fold producer.

The checked [binomial source theory](../../proofs/isabelle/integration/etale/etale/Fermat_Binomial_Negacyclic_Source.thy)
proves the finite negacyclic source identity. The [integral ideal bridge](../../proofs/isabelle/integration/etale/etale/Fermat_Integral_Ideal_Pepin_Bridge.thy)
proves signed-carry telescoping and the sufficient Pépin implication for Fermat
indices at least one. The final theorem assumes that the coefficient vector
equals that exact fold and satisfies the signed carry chain. A refinement of
the Python streamed coefficient recurrence and certificate encoding remains
separate; the theorem is not an unconditional production-checker refinement.

## Rule 60, translated Rule 90 and the Fermat product wheel

Let `R_0 = 1` and `R_(t+1) = R_t XOR (R_t << 2)`. Its set bits are
at positions `2s` for submasks `s` of `t`. With `F_n = 2^(2^n) + 1`,
the finite integer identity is

```text
R_t = product over set bits j of t of (1 + 4^(2^j))
    = product over set bits j of t of F_(j+1).
```

The empty product is 1. For `t = 2^j`, the two set bits are at positions
0 and `2^(j+1)`. For `t = 2^k - 1`, they occupy every even position from
0 through `2(2^k - 1)`, so `R_t = (4^(2^k) - 1)/3`. For positive `m`,
`B_m = 2(4^m - 1)/3` equals `2R_(m-1)` exactly when `m` is a power of two.
These factors describe a binary source. A primorial uses consecutive primes.
The product identity proves neither factor discovery nor primality. It does
show that `R_t` is composite whenever `t` has at least two set bits: split
out one Fermat factor, leaving another factor greater than one. `R_0 = 1`,
and a single set bit at `t = 2^i` gives precisely `F_(i+1)`; whether that
Fermat number is prime remains a separate question.

For `0 <= t < 2^k`, exactly `2^k - k - 1` indices have at least two
set bits. The exceptions are zero and the `k` powers `2^0, ..., 2^(k-1)`,
so at most `k` values in this range can be prime. The conclusion also holds
for arbitrary initial segments: if `2^k <= N < 2^(k+1)`, at most `k+1`
indices below `N` can yield a prime, giving a proportion at most
`(k+1)/2^k`, which tends to zero. Thus composite values have density one;
this does not assert primality for any of the remaining indices.

With the usual Wolfram convention, Rule 60 has the adjacent-bit recurrence
`H_0 = 1` and `H_(t+1) = H_t XOR (H_t << 1)`. Reversing the coordinate
gives its mirror, Rule 102. The shift-by-two recurrence for `R` above is a
translated coordinate form of Rule 90. Both rows use the same submasks.
In `H`, each submask `s` contributes at position `s`, so the factors are `F_j` for set bits
`j` of `t`. The same multi-bit composite and density count applies. At the
all-ones index, `H_(2^k - 1) = 2^(2^k) - 1`: this is 1 for `k = 0`,
3 for `k = 1`, and composite for `k >= 2`. This statement concerns these
particular indices. The theorem `rule60_packed_step` proves the recurrence
for the submask sum. Verification of an executable generator is separate.

Isabelle proves `rule90_lucas_submask` and `rule90_source_even_submask` in
[Pascal_Lucas_Source](../../proofs/isabelle/shared/arithmetic/pascal_lucas/Pascal_Lucas_Source.thy),
and `rule90_packed_source_sum`, `rule90_source_factor_product`,
`rule90_two_bits_factor`, `rule90_multibit_count` and `rule90_half_base_iff_dyadic` in
[Pascal_Lucas_Arithmetic](../../proofs/isabelle/shared/arithmetic/pascal_lucas/Pascal_Lucas_Arithmetic.thy).
The [entry theory](../../proofs/isabelle/shared/arithmetic/pascal_lucas/Rule90_Entry.thy)
proves `rule90_seed_one_entry_under_one_digit_contract` and
`rule90_seed_one_entry_tick` under an explicit one-digit physical-step
assumption. The [physical word proof][physical] discharges that assumption.
For every integer `m >= 2`,
`rule90_physical_seed_one_entry` gives value `2^i` through tick `i = 2m`,
where `rule90_physical_seed_one_entry_tick` gives `B_m + B_m/2 + 1`.

[physical]: ../../proofs/isabelle/families/double_reverse/rule90_physical/Rule90_Physical_Entry.thy

The source-authenticated [typed query](../../src/number_compiler/api/even_reverse.py)
has an opt-in Seed 1, multiplier-2 entry route for dyadic `m >= 4`, only
for ticks `1..2m` under `NUMBER_COMPILER_EXPERIMENTAL_EVEN_H=1`,
subject to its radix, step, bit and scratch guards. Native and
pure installed checks cover that bounded route. There is no general CLI
selector or certified post-entry return in this result. The current
[proof-to-production ledger](../proved-to-production.md) records its evidence
and limits.

## Construction scope

Compact candidate-derived terminal extraction remains an open construction.

[Implementation and validation record](../sprints/week-of-2026-11-08/harmonic-carry-consumers.md).

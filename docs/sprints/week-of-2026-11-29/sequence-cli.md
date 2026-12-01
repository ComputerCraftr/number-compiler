# OEIS routing, offline references, and special-form queries

Period: 2026-11-29 through 2026-12-05 (Sunday–Saturday).

[Week index](README.md)

## Objective

The November 30 work made supported OEIS coordinates directly callable
through one CLI registry, expanded independent offline checks, and restored
the checked Fermat index-four primality route.

## Changes

The case-insensitive registry shares its fixed-source declarations with
argument handling, dispatch and help. The original routes landed through
`d7e35fe7`. The direct first-hit and powers-of-five routes followed at
`88568f0b`. They reuse the existing family sources.
[OEIS commands and reference-only entries](../../cli.md#oeis-commands)

The pinned extracts added at `2c9cdf28` retain original indices, attribution
and checksums. Decimal reversal uses the published multiply-then-reverse
terms at the shifted live tick and checks the initial seed separately.
Binary ×5 reversal retains its own literal control. For continued fractions,
A000351 provides source powers. Exact decimal windows supply ordered
coefficients with digit-plus-one, including zeros, and retain the 539/540
cylinder boundary. The extracts stay outside the wheel.
[Offline reference inventory](../../../tests/support/oeis/README.md)

## November 30 direct projections

- **A006577** uses the positive index as the Collatz seed and counts ordinary
  ticks through the first 1. Seed 1 returns zero. The skip guard and terminal
  descent exclude an earlier 1 inside a composed action.
- **A000351** requests the raw `5^n` source row, including `5^0=1`.
  It checks the output bound before issuance and seeks that row directly.
  The installed exponent-4,096 control made zero continuant, spatial child or
  native calls. Fresh console medians were 112.81 ms pure and 114.98 ms
  native over seven launches. A separate same-owner test had 30 tile hits
  after one issuance. Median warm emission was about 2 µs on both wheels.
  Repeated embedded CLI calls across owners issued separate rows.

## Established results

The installed no-value Fermat-4 primality query now returns `prime` by its
checked signed-rotation anchor. The source anchor `3^{2^{11}}` is `-8`
modulo 65,537. Its certified rotation supplies the four remaining squarings
without query-time replay. The tests check source mutation and explicit
unavailable or exhausted evidence at their own boundaries.
[Signed-rotation theorem](../../../proofs/isabelle/integration/etale/etale/Fermat_Four_Signed_Rotation.thy)

Exact signed Pépin and additive Lucas–Lehmer folds sped up full-residue
developer/reference replay. Bounded reference controls also exercised
Pépin terminal mismatch rejection and the Lucas–Lehmer penultimate root
pair on authenticated states.

## Rejected approaches

A truncated Pépin match cannot prove primality. The bounded Python band
prototype reduced limb-product work but, on its measured control, took
459 µs versus 69 µs for the full-square operation. It stayed outside
production dispatch. The independent modular replay remains available for
differential checks.

## Validation provenance

The F4 tranche passed the registered [`Etale_Primary_Carry` session](../../../proofs/isabelle/integration/etale/ROOT), the
installed primality control and 92 focused guarded tests. At the direct OEIS
follow-up, 275 selected tests and 14,275 default unit tests passed, with no
skips in either set. Fresh native and pure wheels passed pinned and literal
controls through both entry points. P0 at that revision had 69 passes and
five failures.

## December 1 Fermat joint character

At `b611b9d1`, the F6 primality demand checks a preissued relation for
9 divided by 5. The weighted source rows reduce to `0 = 256 mod 512`
under the prime hypothesis. The verifier admits the relation through a
single projected root equality. The independent row controls check the
signed products, the denominators and the weighted coordinates before
contracting the receipt. The F5 eight-bit receipt also verifies, and the
public F5 query retains the factor 641. F4 retains its base-3 receipt.
Its alternate joint rotation verifies the 11-squaring source anchor
when needed. F7 and F8 remain unknown.
[Checked character theory](../../../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy) · [Independent weighted-row tests](../../../tests/sequences/power_numbers/test_fermat_joint_character.py)

Linux x86-64 pure and native wheels passed package and installed checks.
Compared with the prior base-3 annihilator, the F6 decision requires
17 rather than 61 modular squarings. Twelve alternating fresh console
samples per wheel and revision include interpreter startup. The cold API
samples use a fresh query owner, and the warm samples reuse its certificate.

| F6 primality demand | Pure before → after | Native before → after |
| --- | ---: | ---: |
| Fresh CLI | 232.77 → 233.46 ms | 232.81 → 233.83 ms |
| Cold API | 42.54 → 31.80 µs | 42.44 → 31.82 µs |
| Warm API | 5.16 → 5.01 µs | 5.17 → 5.06 µs |

The scoped Isabelle build and 539 guarded focused tests passed. Two
installed F6 tests passed. P0 recorded 69 passes and the five existing
Antihydra source-seven and Mersenne 11/13 failures.
The unfiltered unit run reported 14,593 passes, seven failures and 35
skips for optional extensions or installed-wheel configuration. It took
86.82 seconds with a 1.31 GiB peak. All seven
failures also reproduced on the starting revision `94ab4e4f`. Six are
Comma stage assertions expecting the older proof root, and one is
the Comma concrete-closure fixture. Full acceptance is still open.

At this checkpoint, the tripling matrix still acquired its base-three
root online. The finite F7 control had equal five-bit scaled `G`
coefficients at levels 6 and 7 and wrapped residues of 8 and 14 modulo 32.
The installed tripling control returned the same packet before and after
the decision change.
[Carry scope and counterexample](../../research/fermat-mersenne.md#production-gate)

## December 1 M11 norm-one certificate and signed carry bands

At `289c0ea1` the ordinary Mersenne API and CLI classify 2047 as
composite. The prepared relation implies `0 = 2 mod 4` under the
prime hypothesis. The installed verifier admits unit norms and checks
each signed quadratic product before adding the weighted rows. The
kernel checks the contracted root in the quadratic ring modulo 2047,
including the conditional Frobenius and norm-character laws. The
independent row fixture reconstructs that root from the installed
receipt. The CLI reports no factor unless a separate factor query
supplies evidence.
[M11 theory](../../../proofs/isabelle/integration/etale/mersenne_character/Mersenne_Eleven_Character.thy) · [Independent receipt controls](../../../tests/sequences/power_numbers/test_mersenne_character.py)

The selected witness adds two Jacobi parity rows to 28 multiplicative
rows and one source normalization. It packages 1,260 bytes and costs
32 norm checks, 53 quadratic products and three Jacobi checks. The
plain control has 1,549 bytes, 36 multiplicative rows, 43 norm checks,
68 products and one source Jacobi check. Both use the same verifier.
The installed verifier medians were 215 µs for the plain witness and
175 µs for the selected witness, measured on resident payloads.
Fermat retains the compact projected-root check and its existing
squaring counters. Adjacent Mersenne candidates retain their existing
decision paths.

At `f762432d`, an existing supplied-fold demand authenticates its source
and seam, opens one prefix to obtain the inlet, and propagates the
requested carry band. The guarded stationary binary port also uses
the same column law with its six known raw coefficients. Independent
controls matched 1,446 trace windows, 1,374 split joins and 602 signed
cases. The 64-column installed API band over a 1,024-column supplied fold
returned the same packet on both revisions, using one prefix lookup
in place of 65. On Linux x86-64 the 500-call medians were
897 → 127 µs on the pure wheel and 891 → 127 µs on the native wheel.
The samples include cochain revalidation and exclude construction of
the supplied fold.
[Installed carry and decision controls](../../../tests/validation/runtime/test_installed_mersenne_character.py)

The scoped Mersenne and Fermat proof selections, 526 focused tests,
four installed tests and both fresh wheel checks passed. Repository
policy reported zero duplicate bodies. All reported policy findings
were confined to unchanged semantic names and a validation entry point.
P0 reported 71 passes and three existing failures, two for M13 and
one for the Antihydra source-seven certificate. The unfiltered unit
run reported 14,601 passes, 35 configured skips, and the same seven
Comma failures as the previous run. It completed in 80.74 seconds
with 1.33 GiB peak sampled memory.

## December 1 Fermat tripling and signed carry cutover

At `0d6a5786`, the live Fermat matrix requests a checked starting residue
at each of its nine supported indices. Isabelle generates the 197-byte
receipt from the exact base-three theorems. The packed modulus
`F × 2^b` preserves both the canonical endpoint and the low `b` bits of
the wrap quotient as the request composes ordinary tripling. The
tests cover receiving seams, the canonical minus-one case, tampered
receipts, and refusal at shifted source levels. Installed controls
forbid source exponentiation and row expansion on admitted queries.
[Registered theory](../../../proofs/isabelle/integration/etale/tripling_roots/Fermat_Tripling_Roots.thy) · [Installed projection controls](../../../tests/validation/runtime/test_installed_fermat_negacyclic_packet.py)

At `9ab1d0d2`, Fermat and Mersenne no-wrap ports moved to the stationary
radix source. The supplied-fold API uses the shared signed carry law,
reads one incoming carry, and returns the exact outgoing carry and digits.
Installed comparisons preserved the reported packets for both families.
The three legacy modules and the old stationary method were removed.
The F4 signed rotation, F5 factor 641, F6 joint character, and M11
projected character retain their decision methods.
[Supplied-fold and stationary API controls](../../../tests/validation/runtime/mersenne_character_installed_fixture.py)

Alternating eight before-and-after Linux x86-64 launches per case gave
these median times. Resident API samples include receipt authentication
on every call. The first API call charged receipt loading and first-use
imports and rose from 0.11–0.21 ms to 2.55–2.64 ms across the six cases.

| Fermat matrix request | Pure fresh CLI | Native fresh CLI | Pure resident API | Native resident API |
| --- | ---: | ---: | ---: | ---: |
| F1, 4 ticks | 192.69 → 200.67 ms | 194.69 → 203.95 ms | 42.3 → 99.9 µs | 42.0 → 99.9 µs |
| F4, 11 ticks | 192.14 → 200.00 ms | 193.49 → 203.96 ms | 44.5 → 102.7 µs | 44.4 → 101.7 µs |
| F8, 4,096 ticks | 194.20 → 201.91 ms | 193.38 → 204.45 ms | 129.8 → 106.2 µs | 129.7 → 106.5 µs |

The resident Fermat stationary port took about 10.5 µs versus 14.4 µs.
The 64-column supplied folds were within 4 µs of the 120–122 µs baselines,
including source and seam verification. The installed CLI also matched
the old text output and the F4–F6 JSON decision packets through both
entry points.

The three scoped Isabelle sessions and export identity gate passed. The
tripling session built in 187 seconds with four threads. The proof index,
both fresh package checks, and all 595 focused tests passed. The weighted
unfiltered run accounted for its 14,662 tests exactly once in 83.96 seconds
with 1.35 GiB peak sampled memory. It recorded 14,626 passes, 29 configured
skips, and the same seven Comma failures as the starting revision. P0
recorded 71 passes and the same three M13 and Antihydra failures. The
repository policy comparison had the same findings. Whole-repository
typing and formatting also remain red.

## Remaining work

The powers-of-five benchmark did not establish whole-tile reuse across
independent CLI owners. Exact early source acquisition remains open for the
general special-form terminal probes and other Fermat source levels. The
equal five-bit F7 defect still gives no exact signed lift at those levels.

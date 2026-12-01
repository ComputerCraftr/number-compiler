# Antihydra literal returns and the conditional halt

Period: 2026-11-29 through 2026-12-05 (Sunday–Saturday).

[Week index](README.md)

## Objective

The November 30 proof work connected the arithmetic returns to the literal
six-state Antihydra machine, and bound the arithmetic contract used by the
installed CLI.

## Changes

The checked tape invariant describes the two runs, head, control and
translated separator, including an empty left run. Symbolic sweeps certify
the next section and clock outputs in both parity cases, with intermediate
returns excluded. The zero-ledger odd branch reaches the first F/0 before
any additional move or overwrite. Startup admits the same invariant.
[Proof index](../../proofs.md) · [Antihydra reading guide](../../research/antihydra-mahler.md)

## November 30 arithmetic and machine contracts

The ordinary CLI's arithmetic coordinate is the total value `H`, beginning
8, 12, 18, 27. Each arithmetic return sends `H` to
`floor(3H/2)`. At the checked tape section `H=b+4`. The shifted
coordinate `x=H-8` starts at zero and updates by `floor(3x/2)+4`.
The centered coordinate `D=H-1` starts at seven and follows the centered
Mahler recurrence. The total arithmetic index and a successful physical
return use distinct contracts. [CLI contract](../../cli.md#antihydra-arithmetic-and-physical-observations)

## Established results

If an all-future Z-safe real tail joins a reachable live return at its
centered integer part, the integer parts stay aligned. For any finite
remaining ledger at that join, the ledger goes negative and the literal
machine reaches its first F/0. The proof composes the centered recurrence,
first negative ledger entry and literal first-failure refinement.
[Conditional literal halt theory](../../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Literal_Halt.thy)

## Rejected approaches

Endpoint-only word replay cannot show that the machine followed the
prescribed reads and writes or that it reached the first halt. The formal
argument uses symbolic sweep induction. Bounded Python examples exercise
the implementation's tape and clock behavior.

## Validation provenance

At `2773561f`, the registered Antihydra, Antihydra Mahler Integration and
Mahler Source Transport selections passed. The native arithmetic export
matched the packaged contract. The guarded selection passed 288 tests.
Fresh installed checks exercised both entry points, the first four
arithmetic values, startup and both parity branches. Independent literal
controls covered the exact F/0 time and tape. Local receipts are in
`antihydra-literal-bridge-20261130`.

## November 30 physical receipt and conditional terminal shape

Isabelle checks all twelve compact instructions and the first-visit state
labels and rightward orientation. The quotient-clock proof makes the
admitted parity word's polynomial agree with literal return time. The
terminal theorem gives the first F/0 head, tape and clocks, including
when a compatible all-future Z-safe tail joins a reachable section and
the actual remaining ledger subsequently goes negative.
[Machine convention](../../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Machine_Encoding.thy) ·
[Quotient-clock proof](../../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Cylinder.thy) ·
[Conditional terminal theorem](../../../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Literal_Halt.thy)

The new physical-v1 export covers blank-start return three. The head is at
cell 17 in state E reading a blank after 201 left and 218 right moves.
The ledger is 6 and the value is 27. The verifier checks the machine,
proof and requested index against the exact kernel export without running
the machine. The existing arithmetic-v1 export continues to cover the
total arithmetic sequence.
[Physical release theorem](../../../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Release.thy) ·
[Installed CLI contract](../../cli.md#antihydra-arithmetic-and-physical-observations)

At `c9062444`, the registered Antihydra and Mahler selection and proof-index
audit passed. The arithmetic and physical exports matched the packaged bytes.
The guarded selection passed 280 tests. Fresh Linux x86-64 native and pure
wheel gates passed, including both CLI entry points and refusal of altered
machine, index, value, head, clock or proof fields. The targeted Antihydra
P0 selection passed two checks and failed the existing source-seven
non-halting certificate check. The finite receipt leaves the all-time gate
open. Local evidence is in `antihydra-physical-release-20261130`.

## November 30 gain coefficients and normalized cyclic cuts

The donor ZIP's README matches `antihydra2.md`. The gain observer issues one coefficient of the scaled Antihydra numerator
from the existing arithmetic prefix. At precision `2^w`, forcing after
step `w` contributes zero at every order. A top-near order can require an
even shorter prefix. The short odd-unit binomial and dyadic block paths
share the same neighboring-coefficient transfer. The published work
separates source steps, coefficient terms, factorial steps and block reads
from the conservative work-budget charge.
[Gain receiving proof](../../../proofs/isabelle/shared/arithmetic/s_arithmetic/Gain_Receiving.thy) ·
[CLI coordinates and limits](../../cli.md#selected-gain-coefficients)

The normalized receiver projects only a source-admitted motif. Collatz
supports the normalized sink and finite fixed-tail 3-border cuts in the
CLI. An already issued changing-tail motif is available through its
existing Python owner. The Mahler readout applies to its selected centered
source and refuses a cut past the certified valuation. The existing
full-period consumers retain their faster specialized methods.
[Normalized residue contract](../../cli.md#certified-cyclic-normalized-residues)

The native and pure wheel medians below use the same exact requests on
Linux x86-64. API cold timings include source acquisition and any block
construction. Warm timings reuse the source owner. Forced block timings
are a matched alternate algorithm in the test harness.

| Antihydra request at `T=2^4096`, 96 bits | Selected API cold | Selected API warm | Forced block API cold | Fresh CLI |
| --- | ---: | ---: | ---: | ---: |
| Order 9 | 3.77–3.84 ms | 1.16–1.25 ms | 7.63–7.84 ms | 211–217 ms |
| Order `T−73` | 2.76–2.79 ms | 0.31–0.32 ms | 6.83–6.90 ms | 211–217 ms |
| Order `T/2` | 7.36 ms | 4.86–5.00 ms | — | 228–231 ms |

The 817-step Collatz cut took 8.4–8.8 µs with admission and 3.2–3.3 µs
with the issued ring, against about 143 µs for literal normalized iteration.
Fresh CLI launches took 124–125 ms. Both observations are explicit.

The registered proof selection and proof-index audit passed at `ffec84df`.
Both fresh wheel gates passed. The guarded selection at `7056d4e1` passed
271 tests, including installed positive and refusal cases. Four repository
policy checks passed. The targeted P0
selection passed nine checks and failed the existing source-seven
non-halting certificate check. Independent exact comparisons cover
moderate middle orders and astronomical edge orders. The independent
astronomical middle control checks the low eight bits. Formal refinement of
the dyadic binomial block implementation and source-owner issuance remains
open. Local evidence is in `nc43-gain-receiving-20261130`.

## Remaining work

Existence and timing of a live all-future Z-safe join, existence of a
Z-number, and the standard source-seven machine outcome remain open.
Excluding initial starts in `[7, 7.5)` leaves the later-join possibility
open. The Isabelle model and installed Python checks have separate
validation scopes.

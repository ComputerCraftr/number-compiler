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

## Remaining work

Existence and timing of a live all-future Z-safe join, existence of a
Z-number, and the standard source-seven machine outcome remain open.
Excluding initial starts in `[7, 7.5)` leaves the later-join possibility
open. The Isabelle model and installed Python checks have separate
validation scopes.

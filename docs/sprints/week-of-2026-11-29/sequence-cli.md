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

The F4 tranche passed the registered `Etale_Primary_Carry` target, the
installed primality control and 92 focused guarded tests. At the direct OEIS
follow-up, 275 selected tests and 14,275 default unit tests passed, with no
skips in either set. Fresh native and pure wheels passed pinned and literal
controls through both entry points. P0 at that revision had 69 passes and
five failures. Local receipts are in `fermat-f4-cutover-20261130`,
`pepin-ll-20261130` and `oeis-direct-20261130`.

## Remaining work

The powers-of-five benchmark did not establish whole-tile reuse across
independent CLI owners. Exact early source acquisition remains open for the
general special-form terminal probes. The P0 failures at this checkpoint
were the Antihydra source-seven certificate and four Mersenne 11/13
candidate-bit and installed-consumer assertions.

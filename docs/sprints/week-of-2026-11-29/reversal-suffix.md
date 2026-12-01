# 2rev10 joined boundary checks and suffix-only return

Period: 2026-11-29 through 2026-12-05 (Sunday–Saturday).

[Week index](README.md)

## Objective

The November 30 work moved exact source-issued action lookup before native
dispatch, checked returning decimal boundary observations, and admitted a
default-budget suffix point without building the later physical row.
[Reversal research](../../research/rev10.md)

## Changes

At `4a84eb9d`, the joined boundary controls retained ordered source context
and checked all ten entering digits. At `b5362dad`, the seed-one C0 source
owner could admit a suffix point from an in-place packed frontier. Nine
startup ticks, 2,489 quartet transfers and a final quiet pair represent
9,967 physical ticks. Live workspace and physical span are charged separately.
The bounded miter uses 425 issued digits to certify 417 trailing digits
against every admissible inward digit.

## November 30 default suffix read

| Physical tick | Exact width | Digit at zero-based LSD-first position 414 |
| ---: | ---: | ---: |
| 9,967 | 4,983 | 6 |
| 10,543 | 5,271 | 6 |
| 11,119 | 5,559 | 6 |
| 11,695 | 5,847 | 6 |

The return advances 576 physical ticks and increases width by 288.
Both installed wheels succeeded at the cold default-budget point. Repeated
reads on the same installed source owner took the checked receipt before row
or rail construction, child expansion, native work or solver calls. The
installed owner probes measured about 1.68 s for cold issuance and 2.38–2.67 ms
across three subsequent reads per wheel. These are owner timings.

## Established results

The earlier joined certificate checks seed-one ticks 9,967 and 11,695 at
a 1,728-tick separation and a width gain of 864. The admitted source context
for that certificate was wider than the matching trailing digits. The
later suffix receipt covers the units end only. The leading 415 digits
at the two intermediate suffix returns differ from those at entry.
[Joined controls](../../../tests/validation/reversal/test_reflected_boundary_closure.py) · [Suffix miter controls](../../../tests/validation/reversal/test_suffix_return_miter.py)

## Rejected approaches

At ticks 9,729 and 11,457 the visible 415-digit ends and phase match, but
the 416th low digit differs and changes the demanded low digit after two
ticks. An equal visible band cannot issue a return without its carry and
inward-context checks.

## Validation provenance

The joined tranche's registered `Double_Reverse_Temporal_Refinement` build
and fresh installed guard passed. The packed follow-up passed the registered
session selection, proof index, and 85 final targeted guarded tests, with
separate installed native and pure checks on Linux x86-64. Evidence is in
`reflected-cutover-20261130` and `rev10-packed-suffix-20261130`.

## Remaining work

A default-budget cold join for both ends remains outside the suffix
authority. The joined evidence uses a separately admitted source image with
explicit larger limits. The suffix receipt carries its own source, side,
phase and alignment for later reads.

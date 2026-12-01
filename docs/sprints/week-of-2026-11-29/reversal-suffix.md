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

The joined tranche's registered [`Double_Reverse_Temporal_Refinement` session](../../../proofs/isabelle/families/double_reverse/ROOT) build
and fresh installed guard passed. The packed follow-up passed the registered
session selection, proof index, and 85 final targeted guarded tests, with
separate installed native and pure checks on Linux x86-64. Evidence is in
`reflected-cutover-20261130` and `rev10-packed-suffix-20261130`.

## Remaining work

A default-budget cold join for both ends remains outside the suffix
authority. The joined evidence uses a separately admitted source image with
explicit larger limits. The suffix receipt carries its own source, side,
phase and alignment for later reads.

## November 30 source-strip dispatch

The follow-up through `895b744e` added ordinary digit and band reads
for C0-aligned `2rev10` strips, including a nonperiodic concatenation of
different motifs. The `5rev10` readout uses a nonzero uniform strip that
agrees across every possible physical alignment. A trailing zero can
move that alignment. The `2rev10` single-defect action is an explicit
opt-in for the first two digits of the defect edge. Its local carry
composition adds cold admission cost and leaves the coupled wake to the
exact evaluator. General `5rev10` branching strips still need a source
certificate for exact outer displacement.
[Production scope and derivation](../../research/rev10.md#source-issued-digit-bands)

On Linux x86-64, fresh pure and native wheels at `b0f1e2ff` and
`895b744e` were compared at 512 ticks. Installed API medians in
milliseconds include source admission in the cold read. The baseline
32-digit read uses the available single-digit projection at each
coordinate. The ordinary `2rev10` CLI was timed in a fresh process,
including startup.

| Demand | Pure, before → after | Native wheel, before → after |
| --- | ---: | ---: |
| `2rev10` cold digit | 7.52 → 3.41 | 7.38 → 3.29 |
| `2rev10` warm digit | 0.076 → 0.011 | 0.067 → 0.011 |
| `2rev10` cold 32 digits | 114.59 → 3.43 | 112.43 → 3.28 |
| `2rev10` cold CLI digit | 257.81 → 253.04 | 258.21 → 255.39 |
| `5rev10` cold digit | 3.80 → 0.20 | 3.70 → 0.20 |
| `5rev10` warm digit | 0.304 → 0.004 | 0.298 → 0.004 |
| `5rev10` cold 32 digits | 13.12 → 0.20 | 13.06 → 0.20 |

The mutated-source cold single-digit premium was 0.23–0.60 ms for
`2rev10` and 0.06 ms for `5rev10`. The installed tests checked exact
literal digits, disabled endpoint or row construction on admitted reads,
and observed no native tile work. The nonperiodic `2rev10` 32-digit
demand counted 136 source grammar nodes and 29 interval visits at
admission, then one band hit. The `5rev10` demand inspected 1,631
source digits and recorded one band hit.

With the single-defect opt-in enabled, the native wheel's installed cold
digit took 6.63 ms versus 2.87 ms with the opt-in disabled. A warm digit
took 0.008 ms versus 0.062 ms. The pure wheel had the same trade-off.

Decimal seed zero in reverse/add now reads its dyadic residue at the
source with one counted read and no future witnesses or image
publications. At tick 65,536 the cold installed CLI median went from
384.39 to 161.82 ms on the pure wheel and 376.51 to 157.11 ms on the
native wheel. The warm installed API request on the native wheel went
from 0.202 ms to under 0.001 ms. The seed-196 control used the same exact
fallback and image counts on both revisions.
[Nonzero suffix obligation](../../research/reverse-add.md)

The registered `Double_Reverse_Temporal_Refinement` and
[`Reverse_Residuals`](../../../proofs/isabelle/families/reverse_add/ROOT) sessions passed within their existing limits.
The repository policy follow-up at `e536c76a` moved the single-tick word
machine beside its caller and consolidated the literal test oracle.
Both wheel verification runs, 428 targeted guarded tests, 41 selected
P0 checks and 24 documentation and policy checks passed.
The source-action evidence was recorded with the November 30 validation run.

## November 30 bounded dyadic correction controls

For 5rev10, independent literal comparisons covered 384 correction-only
18-bit endpoints across seeds 1, 168, and 196. The opt-in term method
uses the correction suffix when admitted and takes the exact endpoint
fallback otherwise. The installed CLI still uses the endpoint by default.
[5rev10 correction and fallback tests](../../../tests/sequences/five_reverse/test_dyadic_residue.py)

For reverse/add, the same three seeds gave the exact 18-bit residue with at
most 38 already-issued Q19 corrections in each covered query. The controls
check directional carry and include a run of nines next to a non-nine pair
that fixes its carry. The tests supply the authenticated rows. Ordinary CLI dyadic requests
use the existing modular projection or the seed-zero source read.
[Q19 correction and guard tests](../../../tests/sequences/reverse_add/carry_boundary/test_q19_dyadic_residue.py)

## December 1 selected reversal quotients

The CLI and typed API now ask the existing reversal sources for selected
physical width changes modulo nine. The binary mask selects transitions,
starting at tick zero. The weighted Hermite coefficient uses a separate
18-phase character, and regular digit and band requests still use the
existing source charts. [Definitions and controls](../../research/rev10.md#selected-physical-width-and-weighted-coefficients)

- 2rev10 binds the checked C0 phase to the admitted physical border and
  contracts selected future changes by phase. Seed 196 at tick 4,096 used
  required mask 5 and forbidden mask 16, returned birth residue 3, and
  admitted 16 physical startup steps and 57 source digits. Seed 1 at
  horizon (10^{100}) returned net width residue 4 after 9 steps and 19
  source digits. Whole-cycle arithmetic checks the latter after the C0 entry.
- 5rev10 reads the normalized first pair from the ordered source end and
  low carry seam. Seed 1000 gives net width residue 7 after two selected
  transitions, with four source digits and no rebuilt row. Selecting a
  later tick requires another authenticated seam. The two seed controls
  with borders `3470 … 5410` agree for six steps and disagree on the seventh.
- Decimal reverse/add reads two physical widths through the ordered carry
  ports. The separate authenticated U/V grammar extends coverage to nine
  ticks. Its checked birth word is `101010101`; matching current Gram
  values alone cannot advance the source. The literal 40/50 and padded
  01/10 controls retain the distinguishing carry and normalization.
  [Q19 scope](../../research/reverse-add.md#ordered-carry-correlations)

The bounded 5rev10 and Q19 actions refuse a selection that reaches a
later uncertified transition. The remaining work is to prove physical
successor closure with the distinguishing seams retained. The selected
projections are explicit and the ordinary digit and band dispatchers
continue to use their existing guards.

The installed Linux x86-64 comparison used matching width answers.
Cold API times include source admission. Repeated requests reuse the
compiler. The baseline reads the existing endpoint width, and its
previously cached terms make repeated endpoint requests cheaper.

| Width demand | Pure API cold before → after | Native wheel API cold before → after | Native wheel API repeated before → after |
| --- | ---: | ---: | ---: |
| 5rev10 seed 1000, two ticks | 0.773 → 0.155 ms | 0.786 → 0.154 ms | 0.024 → 0.150 ms |
| Reverse/add seed 599, two ticks | 2.187 → 0.614 ms | 2.202 → 0.610 ms | 0.251 → 0.606 ms |
| Reverse/add U/V, nine ticks | 9.505 → 4.899 ms | 9.494 → 4.430 ms | 0.307 → 4.426 ms |

The 2rev10 selected-birth API took 87–88 µs, versus 106–107 ms for the
independent literal calculation. The old CLI had no selected-birth
projection. Fresh installed CLI timings for the bounded width examples
ranged from 164 to 358 ms after the change. Process startup dominated,
and improvements were mixed across the two wheel modes. The measured
ordinary digit paths retained their previous behavior. A fresh refusal
took 163–173 ms for 5rev10 and 338–359 ms for Q19.

The guarded targeted run passed 164 cases, including fresh installed
pure and native CLI and API controls, independent references, and
mutation and refusal. Installed API instrumentation observed no opened
endpoint, 5rev10 physical row, Q19 child image, or Q19 native segment for
the admitted test cases. Both wheel content and smoke checks passed.
The timed runtime revision was `2c32cca2`.

The registered 2rev10 child checked the exact physical successor, inward
carry agreement and selected-response composition. The registered 5rev10
child checked the two-digit decimal carry seam. The full 5rev10 physical
trim and width bridge retains literal coverage. Q19 reuses the existing
checked U/V physical receipts. The selected P0 run passed 29 cases, and
the repository policy selection passed 10.

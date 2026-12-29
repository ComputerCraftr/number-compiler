# CLI reference

Use `number-compiler FAMILY --nth N` to print a term. Add `--info NAME`
to ask for another result, such as a digit, a count of steps, or a proof
receipt. Use `--no-value` if you only need the information report.
[Console entry point](../src/number_compiler/api/cli.py) ·
[Typed Python queries](#typed-python-queries) · [Metrics reference](metrics.md)

## Find a family or capability

| Task | Start here |
| --- | --- |
| Reverse/add and explicit binary sources | [Reverse/add availability](cli-reversal.md#decimal-reverseadd-availability), [boundary certificates](cli-reversal.md#reverse-boundary-certificates) |
| Multiply/reverse and XOR | [Reversal cuts](cli-reversal.md#finite-continued-fraction-of-the-padded-8-output), [2rev10 rational seeds](cli-reversal.md#exact-rational-2rev10-seeds), [5rev10 observations](cli-reversal.md#five-reversal-observations), [octal XOR](cli-reversal.md#octal-xor-reversal) |
| Collatz and Antihydra | [Collatz observations](cli-collatz.md#collatz-diagonal-carry-observations), [Antihydra observations](cli-antihydra.md#antihydra-arithmetic-and-physical-observations) |
| Prime and power-number queries | [Pascal rows and reversal components](#pascal-rows-and-reversal-components), [prime rank/select limits](#prime-rankselect-resource-limits) |
| Comma terms and forks | [Comma queries](cli-comma.md#comma-terms-and-forks) |
| Digits, matrices and continued fractions | [Output and observations](#output-and-observations), [reversal matrices](cli-reversal.md#reversal-matrices-and-traces), [continued fractions](cli-continued-fractions.md#continued-fraction-observations) |
| Bounds, formats and Python | [Budgets and proof scope](#budgets-and-proof-scope), [exit status](#exit-status), [typed Python queries](#typed-python-queries) |

The family help and each option's guards remain authoritative for its supported
source, output and resource limits.

## Quick examples

Reverse/add flips the digits and adds the reversed number to the original.
For example, one decimal step from 120 gives `120 + 21 = 141`.
The `2rev10` and `5rev10` operations flip the digits first, then multiply
by 2 or 5. For base 6, use `2rev6` or `3rev6`. For base 14, use `2rev14`.
For example, `number-compiler 3rev6 --seed 1 --nth 2` prints 9 in decimal.
Each of these three commands steps through the requested index and refuses
requests beyond the step or state-bit budget.

Collatz divides an even number by 2 or multiplies an odd number
by 3 and adds 1. From 6, the first two Collatz steps give 3 and 10.

```sh
number-compiler --list-families
number-compiler reverse-add --seed 120 --nth 1
number-compiler collatz --seed 6 --nth 2
number-compiler antihydra --help
number-compiler reverse-add --seed 196 --nth 8
number-compiler reverse-add --seed 89 --first-palindrome-within 24 --format json
number-compiler 2rev10 --seed 10 --nth 1
number-compiler 5rev10 --seed 196 --nth 2
number-compiler collatz --nth 64 --seed 27
number-compiler antihydra --nth 64 --info safety.ledger --info temporal.clock
number-compiler fermat --nth 5 --info number-theory.primality --info number-theory.factor --format json
number-compiler mersenne --nth 131 --no-value --info number-theory.primality
number-compiler collatz --events 20 --seed 27 --info arithmetic.hensel
number-compiler collatz --events 20 --seed 27 --info safety.execution --format json
```

Use `number-compiler --list-families` to list the families. Family help
groups term selection, presentation, resource limits, and
observation controls. The observation groups reflect the registered scope of
each control. Shared controls appear once, even when several views consume them.

## Pascal rows and reversal components

Starting from 1, Rule 60 takes the XOR of the current row with its one-bit
left shift. Translated Rule 90 shifts by two bits. Row 3 gives 15 and 85,
respectively. A primality request can identify a proper Fermat factor from
the row index alone. A single selected factor beyond the checking budget
gives an unknown result.

```sh
number-compiler rule60 --nth 3
number-compiler rule90 --nth 3 --no-value --info number-theory.primality --format json
number-compiler collatz --seed 6 --nth 0 --no-value --info temporal.scc --format json
number-compiler reverse-add --seed 196 --nth 0 --no-value --info temporal.scc --format json
number-compiler 2rev10 --seed 17781568 --nth 0 --no-value --info temporal.scc --format json
number-compiler 5rev10 --seed 2580003 --nth 0 --no-value --info temporal.scc --format json
```

The SCC report shows strongly connected components and exits in a bounded
candidate graph. The double-reverse graph tracks both borders. Five-reverse
uses a three-digit prefix and conditional inlet choices. The separate
`source_guard` describes the literal seed at tick zero. A cyclic component
alone cannot authorize skipping physical steps.

Collatz and decimal reverse/add accept this observation at `--nth 0` for
seeds up to 4,096 bits. Collatz reports the two lift-bit successors of
each CRT selector state. A guarded open path can start in a cyclic component.
The first edge uses the accelerated step, so an odd seed takes two physical ticks.
Reverse/add reports the post-step Q19 core. Each edge lists the target ID,
incoming high carry (`null` admits both) and width growth. An initial border
outside the core has no initial ID. A nonempty middle supplies the first carry.

## `2rev10` help groups

The registered controls below accompany the selectors and `--info` on the
`2rev10 --help` page.

<!-- cli-2rev10-groups:start -->
| Help group | Registered controls |
| --- | --- |
| Term selection | `--seed` |
| Output and presentation | `--format`, `--output-base`, `--no-value` |
| Resource limits | `--max-output-bits`, `--max-index-bits`, `--max-steps`, `--max-state-bits` |
| Observation options | `--spatial-pair-bank-position`, `--spatial-bank-morphism-count`, `--temporal-grammar-period`, `--arithmetic-radix-places` |
| Arithmetic observation options | `--arithmetic-modular-kind`, `--hasse-mask`, `--cartier-forbidden`, `--hasse-channel`, `--arithmetic-dyadic-bits`, `--continued-fraction-max-coefficients`, `--continued-fraction-cut-mode`, `--continued-fraction-source-digits`, `--continued-fraction-coefficients`, `--continued-fraction-max-source-digits`, `--continued-fraction-physical-cut`, `--continued-fraction-max-work` |
| Temporal observation options | `--temporal-clock-detail`, `--temporal-accumulator-kind`, `--temporal-closed-form-kind`, `--temporal-matrix-kind`, `--temporal-matrix-steps`, `--temporal-matrix-pair-depth`, `--temporal-matrix-band-width`, `--temporal-matrix-coefficients`, `--temporal-matrix-modulus`, `--temporal-prefix-horizon`, `--temporal-period-samples`, `--temporal-defect-digits`, `--temporal-period-stride`, `--temporal-period-depth`, `--temporal-period-max-lag`, `--temporal-period-drivers`, `--temporal-closed-form-modulus`, `--temporal-open-ring-lookback`, `--temporal-grammar-position`, `--temporal-walsh-start` |
| Spatial observation options | `--spatial-stencil-position`, `--spatial-band-start`, `--spatial-band-count` |
<!-- cli-2rev10-groups:end -->

## Shared observation work

| Requests | Shared work and output |
| --- | --- |
| Reverse/add default `temporal.accumulator` and explicit `--temporal-accumulator-kind alternating` | Both select the same registered accumulator view. |
| Reverse/add alternating accumulator and mod-99 innovation matrix | Both use the same powered mod-99 source action. The matrix needs the source reversal residue. Each request keeps its own packet. |
| Antihydra `spatial.tape` and `arithmetic.twisted` | Both request the same signed tape with the same controls. A joint query shares the tape and publishes both observation names. |
| `temporal.matrix` and `temporal.matrix.trace` | A joint query shares the admitted matrix action. The trace packet carries the explicitly demanded chronological detail. |
| Reverse/add `temporal.stencil` and `2rev10` `spatial.stencil` | The former observes chronological carry and borrow structure. The latter selects an LSD-indexed spatial position under the reflected source law. |

## Indices and parameters

The CLI checks index syntax and bit limits before sizing a marked digit
window. Noninteger multiply/reverse requests need an even tick, and the
anchored XOR real route needs tick two. An exact integer root such as
`sqrt(4)` follows the integer clock. Reverse/add retains odd rational ticks.

For value requests the registry checks mandatory source limits and proven
lower bounds on output size before constructing an evaluator. Execution
still enforces intermediate and final limits. A fallback step limit applies
only when the corresponding fallback runs.

`--nth-power10 K` selects the exact index `10^K` for an integer `K ≥ 0`.
`K=0` selects index 1. It is mutually exclusive with `--nth`, `--events`,
and `--first-palindrome-within`. `--max-index-bits` defaults to 1,000,000 and bounds
both explicit and power-of-ten indices before construction; invalid inputs or
exhausted budgets exit 2. No expression or floating-point parser is involved.
These selectors retain each family's index unit and do not imply cheap
execution at that horizon.

```sh
number-compiler collatz --seed 27 --nth-power10 6
number-compiler comma --nth-power10 8 --info metrics --format json
number-compiler fermat --nth-power10 3 --no-value --info metrics --format json
```

### First palindrome search

A palindrome reads the same forwards and backwards, such as 141. For
decimal `reverse-add` and `2rev10`, `--first-palindrome-within N` searches
physical generations 1 through N, inclusively. The seed is generation zero.
A successful value is the earliest generation, or `none` if the entire interval
has been excluded. JSON reports `first_generation` and `searched_through`
under `info["first-palindrome-within"]`. At horizon zero these are `null` and
`0`. Reverse/add can certify a bounded prefix of up to 4,096 physical steps per search.
An earlier hit answers a longer request. When a longer interval remains open,
JSON reports the last covered generation in the unresolved result. Double
reverse uses its source and step budgets. A budget refusal has a nonzero exit
status.

### Power-of-ten index display

Compact queries present the coordinate as
`{"index": {"encoding": "power10", "exponent": 6}}` in JSON and information
packets. Diagnostics keep the coordinate compact; symbolic output uses `10^K`.
Ordinary `--nth` presentation is unchanged. Execution still receives an exact
binary integer. For example, `--nth-power10 6 --max-index-bits 19` refuses
before sequence construction: one million requires 20 bits.


### Family index units

Reverse/add, double-reversal, five-reversal and Collatz count iterations from the supplied
source at index zero. Antihydra's arithmetic return index starts at 0 with
value 8. [Antihydra arithmetic and physical observations](cli-antihydra.md#antihydra-arithmetic-and-physical-observations)
Named prime queries use zero-based positions at or above `--start`. Fermat uses
its zero-based sequence index, and `mersenne` uses a positive exponent. The
[OEIS commands](#oeis-commands) use their own published coordinates.

## Grouped result views

Use each view flag more than once to request several results under one
information category. Unsupported combinations fail at parsing. JSON puts
each selected view under `info[category]["views"][view]`, with its law, clock
unit, coordinate, authority scope, status, and value. Compatible views share
one source preparation. Each value retains its own precision and coverage.

<!-- cli-views:start -->
| Category | View flag | Views |
| --- | --- | --- |
| `arithmetic.modular` | `--arithmetic-modular-kind` | `dyadic` (reverse-add, 2rev10, 5rev10), `endpoint` (reverse-add, 5rev10, collatz, antihydra), `residue` (reverse-add, 2rev10), `mixed-adic` (2rev10), `digit-field` (5rev10) |
| `temporal.clock` | `--temporal-clock-detail` | `residue-period` (2rev10), `defect-samples` (2rev10) |
| `temporal.accumulator` | `--temporal-accumulator-kind` | `alternating` (reverse-add, 2rev10, collatz), `single` (collatz) |
| `temporal.closed-form` | `--temporal-closed-form-kind` | `source-action` (reverse-add, 2rev10), `endpoint` (2rev10, 5rev10) |
| `safety.ledger` | `--safety-ledger-detail` | `finite-guard` (antihydra), `finite-safety` (antihydra) |
| `temporal.macro` | `--temporal-macro-kind` | `executed` (collatz), `graph-action` (antihydra), `graph-path` (antihydra) |
<!-- cli-views:end -->

### Factored Fermat and Mersenne candidates

For a supported candidate, the compiler can multiply in a small polynomial
quotient and check whether a coefficient shares a proper divisor with the
candidate. For example, `mersenne --nth 47 --info number-theory.factor`
finds `2351` and reports its exact cofactor. The packet identifies the
polynomial and counts the modular coefficient products used to obtain the
result. A quotient that finds no divisor leaves any other decision method
in control. [Proper-factor theorem and quotient laws](../proofs/isabelle/integration/etale/factored_quotient/Special_Factored_Quotient.thy)

To inspect the raw binary word behind an issued factor recipe, add
`--factor-quotient-band START,COUNT` with the factor observation. The start
counts from the least significant bit and the count is at most 64. Use
`COMPONENT,START,COUNT` to select a zero-based component of a sum or
difference. The band reports the physical predecessor word and identifies the
sign and reflection used separately by the coefficient action.
Supply up to four `START,COUNT` pairs in one flag to read ordered bands from
the same checked source. An optional component precedes all the pairs. The
combined count is charged against the output limit, and the JSON response
places multiple results in `quotient_bands` in request order.

```sh
number-compiler mersenne --nth 223 --no-value --info number-theory.factor \
  --factor-quotient-band 112,32 --format json
number-compiler mersenne --nth 223 --no-value --info number-theory.factor \
  --factor-quotient-band 96,32,128,16,111,32 --format json
```

On macOS ARM64, a native wheel uses the bounded word-RAM leaf for an unresolved
seam. Set `NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT=0` to use the Python
receiver. Other platforms can build the leaf with
`NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT=1` and enable it with
`NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT=1`. Reused whole tiles and
factor-only requests need no native dispatch.

## Event and certificate selectors

Collatz `--events E` selects accelerated odd events from an odd seed, requires
`--info`, and has no ordinary term value. It is exclusive with both term selectors.
Explicit `--radix`, `--output-base`, and `--max-output-bits` are rejected for
this selector because they configure a term output. Event help lists its own
information choices; `metrics` currently applies to term queries only.
Certificate verification is exclusive with term selectors and observation
options. Explicit options belonging to another family or observation are errors.

## Output and observations

The default stdout contains only the exact digits. `--output-base B` selects a
base from 2 through 36. `--format symbolic` requests the existing symbolic term
description. Requested information is a JSON dictionary on stderr. Repeated
`--info` names are deduplicated and evaluated once. `--info temporal` is a
snapshot-only summary: it reports the requested clock and already-published
projection metadata, and lists supported temporal details without activating
them. Detailed packets use namespaced IDs such as `temporal.clock`,
`spatial.stencil`, and `arithmetic.hensel`.

`--format json` writes one stdout object with `family`, `index`, `index_unit`,
`output_base`, `value` and `info`; no information is written to stderr. The value
is a digit string, or null for information-only requests. `--no-value` requires
information and skips term rendering. Metrics describe work performed in this
query. Metrics bypass digit rendering; family-specific construction may still
be required (prime rank/select computes its selected endpoint).

Every CLI information packet carries `family`, `kind` (the requested info name),
`index`, `index_unit`, and `status`. Family-specific values and completion counts
remain separate: physical iterations and accelerated odd events are different
units. Antihydra uses `macro_returns_after_startup`; Collatz terms use
`physical_iterations` and event queries use `accelerated_odd_events`.

Work-counter inventories are emitted only through `--info metrics`. Schema 9
execution metrics use a read-only scalar-ledger snapshot after all requested
work. Reporting never invokes semantic audits or inventory callbacks:
`audit_complete` is false and an unperformed comparison is omitted. The `reporting`
lane records counter extraction size separately from execution work; it does
not measure dataclass-to-dictionary conversion or JSON serialization. Explicit
Python audited metrics remain available.
Families without a live execution ledger omit execution metrics.

### Carry and matrix packet options

The explicit `spatial.carry-gram` reverse/add observation folds the selected
decimal pair field in least-significant-first order. It reports four ordered
carry-inlet responses and five signed correlation polynomials evaluated at
`1 + ε` modulo `ε^3` and 1,000,000,007. The two inlet bits enter from
opposite ends. The coefficients are finite source observations.
At generations 3 and 9, setting `NUMBER_COMPILER_ENABLE_UV_GRAM=1` lets
this observation check the initial decimal pair grammar for a complete
ordered U/V tiling. An admitted source reports the number of skipped
physical ticks in `work.physical_ticks_skipped`. Other sources use the
ordinary Q19 projection under the same resource limits.

```sh
number-compiler reverse-add --seed 599 --nth 3 --no-value --info spatial.carry-gram --format json
```

The following capability table is generated from the CLI registry. `number-theory.root` requires `--defect`; reverse/add and Collatz seed requirements are described above.

`--info temporal.open-ring` demands a finite source-owned inward bank for
`reverse-add` or an open-inlet bank for `2rev10`. Use
`--spatial-pair-bank-position` and `--spatial-bank-morphism-count` to select
its pair window. For `2rev10`, `--temporal-open-ring-lookback` selects 1–32
certified two-step transitions (default 8). Packets explicitly distinguish
finite source admission from unbounded repetition; an unclosed inlet cannot
supply a future periodicity claim. Metrics and ordinary digit output do not
automatically demand this observation.

`--info temporal.matrix --temporal-matrix-steps N` requests a finite
source-guarded transfer beginning at the selected term. `N` counts physical
recurrence ticks, independently of the family's main query index unit. Pair
transfers use `--temporal-matrix-pair-depth`. Packets explicitly identify pair
coordinate order: reverse/add uses lower/LSD then upper/MSD; `2rev10` uses
upper/MSD then lower/LSD. Reverse/add admits depths 1–12; `2rev10` admits
1–16; powered endpoints use bounded point queries into its admitted causal halo. `2rev10`
requires an even horizon because one internal paired action spans two physical
ticks, with powered horizons through 4,096 ticks. Fermat carry transfers use `--temporal-matrix-digit-position`; their
horizon counts ordinary tripling ticks on the selected terminal source, not
successive Fermat indices. The Mahler center is selected from its source width. Coordinate kinds and admitted limits are declared by the family
registry; two equally sized matrices need not have the same state space.

The matrix is published directly under `info["temporal.matrix"]`, separately
from `temporal.macro` and `arithmetic.mahler`. Its finite source and conditional
relation are distinguished, and the packet itself conveys no execution or
infinite-repetition authority. Ordinary output, temporal summaries and metrics
never request these detailed matrix observations.

`--info temporal.matrix.trace` explicitly requests chronological detail under
its packet's `trace` field. A combined matrix and trace request shares one
source admission and observation. `2rev10` traces are bounded to 128 physical
ticks; Fermat and Mersenne traces to 64 steps. Trace demands do not select a
competing execution algorithm. Oversized traces are rejected before construction.

Mersenne source-transfer uses the norm-one matrix associated with the selected
Mersenne value, evaluated through bounded residues. The source exponent may
occupy up to 4,096 bits. Its horizon unit is
`trace-squaring-steps`, not recurrence ticks or successive Mersenne indices.
Neither this transfer nor Fermat's ordinary-tripling transfer supplies a
primality certificate. Both support bounded horizons through 4,096 steps.

For Fermat indices 0–8, `--temporal-matrix-kind negacyclic` projects the
selected source through up to 4,096 ordinary tripling ticks in the ring
modulo `2^W + 1`, where `W = 2^index`. The source fixes the width, so this
view takes no digit-position option and has no chronological trace. The
installed package reads the checked base-three starting residue for the
selected index from the [root proof export](../proofs/isabelle/integration/etale/tripling_roots/Fermat_Tripling_Roots.thy).

```sh
number-compiler fermat --nth 2 --no-value --info temporal.matrix \
  --temporal-matrix-kind negacyclic --temporal-matrix-steps 3 --format json
```

The packet gives the canonical endpoint, the low 32 bits of the wrap
quotient measured from the tick-zero residue, and the signed inlet split.
At index 2 the starting residue is 16. After three triplings, dividing
`16 × 27` by 17 gives quotient 25 and endpoint 7. The packet's proof scope
is this arithmetic observation. Primality uses separate evidence.

`fermat --info number-theory.primality --ordered-carry-windows` adds fixed,
ordered carry samples from the terminal physical-tripling source for Fermat
indices 0–16. It uses bounded radix residues and source periods, without
materializing the power of three or enumerating its period. This is an optional
arithmetic projection: it does not certify the full square-carry cochain or
change an unresolved primality result. Ordinary primality queries omit it.

`2rev10 --info temporal.birth-layers` follows the canonical moving boundary
through a finite source-issued suffix. `--spatial-bank-morphism-count` selects
1–16 retained pairs and `--temporal-open-ring-lookback` selects at most 160
F-steps for this demand. Reported return periods describe the conditional inlet
model; they do not extend the source certificate beyond its checked horizon.
The ordinary `temporal.open-ring` demand retains its 32-F-step limit.

<!-- cli-capabilities:start -->
| Family | Index unit | Parameters | Term information | Event information |
| --- | --- | --- | --- | --- |
| `reverse-add` | `iterations` | `--seed`, `--base` | `temporal`, `metrics`, `temporal.scc`, `spatial.mirror`, `spatial.carry-gram`, `temporal.macro`, `temporal.matrix`, `arithmetic.hasse`, `arithmetic.modular`, `temporal.accumulator`, `temporal.mirrored-diagonal`, `temporal.open-ring`, `temporal.closed-form`, `temporal.stencil`, `spatial.bank-morphism`, `temporal.matrix.trace` | — |
| `coprime-reverse-cut` | `iterations` | `--seed`, `--radix`, `--multiplier` | `arithmetic.continued-fraction` | — |
| `2rev6` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `3rev6` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `2rev14` | `iterations` | `--seed` | `metrics`, `arithmetic.continued-fraction` | — |
| `2rev10` | `iterations` | `--seed` | `temporal`, `metrics`, `temporal.matrix`, `temporal.closed-form`, `arithmetic.hasse`, `arithmetic.modular`, `temporal.accumulator`, `temporal.clock`, `temporal.carry-safety`, `temporal.scc`, `spatial.stencil`, `spatial.digit-band`, `spatial.hermite`, `temporal.bank`, `temporal.open-ring`, `temporal.birth-layers`, `spatial.pair-bank`, `spatial.bank-morphism`, `spatial.bank-window`, `temporal.grammar`, `temporal.radix-walsh`, `arithmetic.radix25-shift`, `arithmetic.continued-fraction`, `temporal.matrix.trace` | — |
| `5rev10` | `iterations` | `--seed` | `temporal`, `arithmetic.continued-fraction`, `metrics`, `temporal.bank`, `temporal.scc`, `arithmetic.modular`, `arithmetic.hasse`, `temporal.closed-form`, `temporal.matrix`, `spatial.digit-band`, `spatial.hermite`, `temporal.matrix.trace` | — |
| `xor2rev8` | `iterations` | `--seed` | `spatial.digit-band`, `spatial.hermite`, `metrics` | — |
| `xor3rev8` | `iterations` | `--seed` | `spatial.digit-band`, `spatial.hermite`, `metrics` | — |
| `collatz` | `physical_iterations` | `--seed`, `--radix` | `temporal`, `metrics`, `temporal.scc`, `temporal.matrix`, `temporal.clock`, `temporal.accumulator`, `temporal.diagonal-carry`, `temporal.carry-bellman`, `temporal.carry-hermite`, `temporal.macro`, `temporal.innovation-borrow`, `arithmetic.normalized-residue`, `temporal.matrix.trace` | `temporal`, `temporal.clock`, `arithmetic.modular`, `arithmetic.twisted`, `arithmetic.hasse`, `arithmetic.hensel`, `arithmetic.tropical`, `arithmetic.factor`, `safety.execution` |
| `antihydra` | `macro_returns_after_startup` | — | `temporal`, `metrics`, `temporal.matrix`, `arithmetic.raw-suffix`, `safety.seed-exclusion`, `safety.seed-count`, `safety.seed-range`, `arithmetic.borrow-span`, `safety.ledger`, `safety.certificate`, `temporal.clock`, `arithmetic.modular`, `spatial.tape`, `arithmetic.twisted`, `temporal.spacetime`, `temporal.diagonal-carry`, `arithmetic.hasse`, `arithmetic.gain-hasse`, `arithmetic.normalized-residue`, `arithmetic.hensel`, `arithmetic.mahler`, `arithmetic.continued-fraction`, `temporal.macro`, `arithmetic.tropical`, `arithmetic.factor`, `temporal.matrix.trace` | — |
| `comma` | `oeis_index` | — | `temporal`, `metrics`, `temporal.clock`, `arithmetic.tropical`, `safety.certificate` | — |
| `prime` | `prime_index` | `--start` | `metrics`, `arithmetic.hex-carry` | — |
| `rule60` | `iterations` | — | `metrics`, `number-theory.primality`, `number-theory.factor` | — |
| `rule90` | `iterations` | — | `metrics`, `number-theory.primality`, `number-theory.factor` | — |
| `fermat` | `fermat_index` | — | `temporal`, `metrics`, `temporal.matrix`, `number-theory.primality`, `number-theory.factor`, `number-theory.root`, `temporal.matrix.trace` | — |
| `mersenne` | `mersenne_exponent` | — | `temporal`, `metrics`, `temporal.matrix`, `number-theory.primality`, `number-theory.factor`, `number-theory.root`, `temporal.matrix.trace` | — |
| `comma-branches` | `comma_fork_index` | — | `metrics`, `safety.certificate` | — |
<!-- cli-capabilities:end -->

### Primality and factor observations

Family help lists the applicable projection parameters. Primality and factor
discovery run only when explicitly requested. UNKNOWN remains unresolved;
there is no classical primality fallback. A conditional factor result may say
`not_found` for a decided composite; this says nothing about primality.
An undecided special-number factor query reports `unknown` and exits 3.
Printed witnesses retain their
checked integer target and discovery accounting.

`number-compiler fermat --nth 4 --no-value --info number-theory.primality --format json`
reports `prime` with method `fermat-source-signed-rotation`. Isabelle proves
the result in [`fermat_four_source_anchor_prime`](../proofs/isabelle/integration/etale/etale/Fermat_Four_Signed_Rotation.thy).

Fermat index 6 resolves as composite with
`fermat-joint-9-over-5-character`. The verifier checks a short modular
identity that would contradict the behavior of 9 divided by 5 in a prime
ring. The separate base-3 annihilator is available if the joint receipt
fails validation. Both certificates make a decision without supplying
a factor. [Joint-character proof](../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy)

`number-compiler mersenne --nth 11 --no-value --info number-theory.primality --format json`
reports `composite` with method `mersenne-norm-one-character`. The
certificate's `character_replay` reports the checked relations, source norms,
quadratic products and Jacobi signs. That work belongs to the certificate
issuance, with a separate budget and status for an explicit factor request.
[M11 character proof](../proofs/isabelle/integration/etale/mersenne_character/Mersenne_Eleven_Character.thy)

Mersenne index 13 resolves as prime using the checked source divisor
progression. Each prime divisor must equal 1 modulo 26. The only candidates
through the square-root bound are 27, 53 and 79, and none divides 8191.
[M13 divisor proof](../proofs/isabelle/integration/etale/etale/Mersenne_Thirteen_Progression.thy)

## Exit status

| Exit | Meaning |
| --- | --- |
| 0 | The requested calculation completed. |
| 2 | Invalid input or an exhausted resource budget. |
| 3 | Requested information remains unknown or unavailable, or the request reached a certified domain boundary. |

With `--format json`, a budget refusal now writes one object to stdout,
for example `{"status":"budget_exhausted","error":{"message":"prime work budget exceeded (--max-prime-work)"}}`.
No scalar, seed list, partial observations or estimated bounds accompany it,
even for multiple `--info` options. In text mode the diagnostic goes to
stderr and stdout stays empty. Invalid flags still produce a usage or
validation diagnostic on stderr. A certified sequence boundary keeps its
existing `unresolved_sequence_boundary` error and exit 3.

## Dyadic residue queries

### Selected gain coefficients

`antihydra --info arithmetic.gain-hasse` reads one coefficient of
`P_T(3+z)` modulo `2^w`. The selected index is `T`, and
`--arithmetic-gain-order` chooses the power of `z` (default 0).
`--arithmetic-gain-coordinate total` uses `P_T(3) = 2^T H_T`.
Choose `excess` for `P_T(3) = 2^T (H_T-8)`. These are scaled
numerators. The tape Hasse observation and the normalized integer
residue have separate contracts.

```sh
number-compiler antihydra --nth-power10 100 --no-value --info arithmetic.gain-hasse --arithmetic-gain-order 9 --arithmetic-gain-bits 96 --format json
```

The receiver uses an authenticated prefix of at most `w` arithmetic
steps and contracts the rest at the requested order. Near the top degree,
even fewer source steps can contribute. Order and horizon each allow up
to 4,097 bits. Precision is 1 through 128 bits (default 32). The bounded
arithmetic source still observes `--max-steps` and `--max-state-bits`.
`--arithmetic-gain-max-work` can tighten the default cap of 1,000,000
charged units. The packet reports the selected algorithm, prefix size,
coefficient terms, odd-factorial steps, block reads, and charged work.

### Certified cyclic normalized residues

`arithmetic.normalized-residue` reads a low binary band after
`--arithmetic-normalized-steps` steps (default 0). Specify 1 through
4,096 bits with `--arithmetic-normalized-bits` (default 32).

```sh
number-compiler collatz --seed 1 --nth 0 --no-value --info arithmetic.normalized-residue --arithmetic-normalized-steps 5
number-compiler antihydra --nth 0 --no-value --info arithmetic.normalized-residue --arithmetic-normalized-steps 3
```

Collatz reads from the seed (`--nth 0`). Each odd normalized step
combines `3x+1` with the first halving, so the sink motif is
`1 → 2 → 1` and the first command reports 2. The existing fixed-tail
3-border source can also admit a finite cut. Antihydra anchors the
readout at the centered value `D=H-1` of the selected arithmetic index.
From `D=7`, the checked motif supplies the first three centered steps
`7 → 11 → 17 → 26`. A requested cut beyond the certified valuation
reports `unknown`. Ordinary Collatz ticks and Antihydra values keep
their existing meanings.

### Reversal residues

For reverse/add, `2rev10`, and `5rev10`, the `dyadic` modular view returns
the remainder after division by `2^bits`. Set the precision with
`--arithmetic-dyadic-bits` from 1 through 128. The default is 18 bits.

```sh
number-compiler 2rev10 --seed 1 --nth 300 --no-value --info arithmetic.modular --arithmetic-modular-kind dyadic --arithmetic-dyadic-bits 18 --format json
```

Admitted seed-one `2rev10` requests can use the correction certificate for
up to 18 bits. Source and resource guards govern admission. Other `2rev10`
requests use the exact term projection. Reverse/add uses its exact modular
projection, and `5rev10` reads the exact endpoint. [Proof and executable scope](proofs.md#dyadic-reversal-readouts)

## Budgets and proof scope

`--max-output-bits` controls value output and defaults to 1,000,000.
Antihydra's `--max-steps` and `--max-state-bits` default to 4,096;
`--max-observer-terms` defaults to 1,000,000 projection operations.
Applicable observation defaults remain 4,096 for the event-selector
`--max-events`, the clock-specific `--temporal-clock-max-events` and
`--temporal-clock-max-digits`, and reverse/add's `--max-digits`; 1,000,000 for
`--max-candidate-bits`; and 4,096 for `--max-factor-products`. Index admission has its separate `--max-index-bits`
limit described above. These are admission limits, not a
promise of inexpensive arbitrary-size jumps.

The budget flags limit the work a request can perform. Each certificate
describes what was checked for that request.
[Current release gates](release-status.md) · [Proof index](proofs.md)

## Prime rank/select resource limits

Prime queries discover a consecutive prime prefix through the exact square-root
boundary using the shared Legendre count DAG. Short relative queries with
`--start` at least 10,000 and `--nth` at most 128 can scan candidates in
the coprime residue classes modulo 210. Each scan batch uses the committed
factor prefix to test its candidates in increasing order. Other queries use rank
descent and retain intermediate count states across ranks.

```sh
number-compiler prime --nth 1000 --info metrics
number-compiler prime --nth 0 --start 10000 --max-prime-states 131072 \
  --max-prime-work 1000000 --max-prime-stages 4096
number-compiler prime --nth 10000 --prime-count-mode balanced
```

The optional native prime count kernel supports `--prime-count-mode balanced`
and `hybrid`. Build it with `NUMBER_COMPILER_BUILD_NATIVE_PRIME=1`; requesting
one of those modes without the kernel reports an error. On Linux x86-64 with
the kernel installed, `auto` selects balanced counting for zero-based indices
4,097 through 1,000,000, starts below 2²⁴, and the default prime budgets.
Other requests, including requests without the extension, use the source-owned
rank path. `legacy` always selects that path. A native budget refusal remains
a refusal. The spatial wheel consumer admits a complete band when its
fixed-depth or periodic source guard holds, and retains exact refinement for
remaining intervals.

These positive prime-only limits default to 131,072 completed DAG states,
1,000,000 charged work steps, and 4,096 factor stages (including seed 2).
Refusal returns exit code 2 without a fallback. Work counts DAG-frame visits,
factor appends, rank and discovery admission, and wheel probes and trial divisions.
Cache hits count reuse that avoids scheduling or
evaluating a state, not every backing-map read. Operand-bit work sums accounted
operand widths; neither counter is a timing or bit-operation bound. `prime_retained_entries` reports the states
and factors retained at query completion before disposal; the memo and factors
are released when selection returns. `prime_peak_pending_frames` reports local
traversal storage. Historical `prime_block_compilations` now counts finite window
rank queries; `prime_max_block_length` retains its odd-window units. The Python
selector's `leaf_length` argument remains an initial-window hint (default 8).
Rank descent ends at one candidate. The initial size uses four times the requested
rank, with exact doubling when necessary. It assumes no prime-density bound.

This finite production bridge does not establish cheap unbounded prime-stage
discovery or the unresolved cross-family terminal and powered-construction proofs.

### Ordered hexadecimal carry comparison

`arithmetic.hex-carry` compares two ordered hexadecimal multiplications
using the consecutive prime source starting at 7. The observation starts
from 2. At each prime it sorts the previous swapped result's nonzero
nibbles in ascending most-significant order and compares that word with
its positionwise `1` ↔ `B` swap. The swapped product supplies the next row.
The bounded observation accepts `--start 7` and zero-based ranks 0–1,024.

```sh
number-compiler prime --start 7 --nth 14 --no-value --info arithmetic.hex-carry \
  --prime-hex-carry-mode paired --format json
```

Both products include the terminal high carry. The packet gives both
ordered matrices modulo 5 and 25 in row-major order, using the nibble
itself as the continued-fraction coefficient. Matrix order is
most-significant first while physical carry moves from the units end.
The default `auto` mode uses exact multiplication and digit folds for short
reads. On Linux x86-64 with the native extension, it batches 128 or more
unrequested rows in order and builds the two requested products at the end.
A short continuation uses the literal path again. When the native sieve
is available, the owner checks each ordered batch of up to 64 factors
against the remaining odd candidates and the original trial-division
work charges. `native_factor_segments` counts verified batches. A missing
kernel or insufficient scratch space keeps scalar discovery available. Use `literal` to request
direct multiplication throughout.
For long requests, `paired` advances unrequested rows by their exact swapped
digit populations and constructs the ordered products at the requested row.
`histogram_only_steps` reports the prefix steps that used this projection.
The experimental `paired-native` mode uses a bounded native histogram step
when the extension and supported word sizes are available, otherwise it uses
the same portable step. `native_histogram_steps` counts native calls.
The experimental `paired-window` mode composes bounded source-issued prime
windows in native code when available; otherwise it follows the same exact
histogram fallback. It still acquires each prime and builds one transfer per
factor; batching reduces Python/native crossings. Its window counters report
admitted batches and factors, not an unopened interval or a temporal jump.
The explicit `paired` mode powers repeated emits once both carries are
fixed and lifts a pair modulo 25 only when its actual digits agree modulo
5. Other pairs use exact separate products. Work counters count carry
updates, rejected input positions, and matrix fragments. Prime selection
without this observation continues to use its existing rank route.

## OEIS commands

`number-compiler --list-families` lists the supported OEIS identifiers and named
families. An identifier accepts any letter case. Pass `--nth N` or
`--nth-power10 K` using the published coordinate. JSON reports the canonical lowercase identifier in `family` and identifies
the coordinate in `index_unit`.

<!-- cli-oeis:start -->
| Command | Offset | Exact value |
| --- | ---: | --- |
| `A000040` | 1 | One-based prime rank, starting at 2. |
| `A000215` | 0 | Fermat numbers by index, starting with 3. |
| `A000225` | 0 | Mersenne numbers by exponent, including 2^0 - 1 = 0. |
| `A000351` | 0 | Powers of five by exponent, including 5^0 = 1. |
| `A000720` | 1 | Number of primes less than or equal to the index. |
| `A006577` | 1 | Ordinary Collatz ticks to the first 1, with the index as the seed. |
| `A006960` | 0 | Decimal reverse/add from 196, including the seed at index 0. |
| `A008884` | 0 | Physical Collatz trajectory from 27, continuing through 1, 4, 2. |
| `A036447` | 0 | Double then reverse decimal digits, starting from 1. |
| `A045539` | 0 | Multiply by five then reverse decimal digits, starting from 1. |
| `A367620` | 1 | One-based Comma sequence, starting from 20. |
| `A386792` | 0 | Antihydra arithmetic state from 8, indexed by arithmetic returns. |
| `A400003` | 1 | One-based smaller/larger fork choices on the source-20 safe path. |
<!-- cli-oeis:end -->

```sh
number-compiler A000040 --nth 1
number-compiler a000720 --nth 100000
number-compiler A045539 --nth 5 --format json
number-compiler A000225 --nth 0
number-compiler A000351 --nth 3
number-compiler A006577 --nth 27
```

The numbered commands accept value and JSON output, `--output-base`,
`--max-output-bits`, `--max-index-bits`, and `--info metrics`.
Metrics on A036447 and A045539 describe their source term before the exact
division. The zero boundary of A000225 reports its direct source work as
unavailable. Fixed source flags shown in the
command's help accept their declared value. Use named families for
family-specific observers, symbolic output and alternate seeds or radices.
A367620 retains the Comma term observations and resource controls. A400003
uses the fork coordinate described below.

For A036447 and A045539, the adapter takes the seed-one live term at tick
`N + 1` and divides by 2 or 5 exactly. This changes the operation order to
multiply first and then write the decimal digits backwards. The normal physical
step and state budgets still apply. A006577 uses the index as its seed and
counts individual Collatz steps through the first 1. It returns 0 for seed 1
and 111 for seed 27. The route refuses a query if it cannot certify a first
hit within 4,096 ordinary steps and 4,096 state bits. A008884 indexes the
trajectory from seed 27, including the subsequent cycle `1 → 4 → 2 → 1`.
A000351 returns the decimal source value `5^N`, including 1 at index 0.
It admits the requested full row against the powers-of-five source limit of
4,096 and the output bit budget before requesting its packed digits.
A repeated read by the same source can return its authenticated packed row
directly. Separate CLI requests acquire their own source rows.
A386792 reports the arithmetic sequence starting at 8.
[Antihydra index and tape outputs](cli-antihydra.md#antihydra-arithmetic-and-physical-observations)

The [pinned OEIS references](../tests/support/oeis/README.md) also cover these
distinct questions. They remain offline test data.

| Reference | Why it stays a test reference |
| --- | --- |
| A000043, A000668 | These enumerate Mersenne-prime exponents and values by rank. The supported Mersenne calculation takes an exponent directly. |
| A065318 | Each row selects a seed whose first decimal reverse/add palindrome occurs at tick 24. The CLI can search from a supplied seed. Indexed selection over those seeds needs a separate ranked producer. |

## Homogeneous growth projections

This view tracks the size of a multiplier built from the steps. For
example, a factor of 3 followed by division by 2 gives a multiplier
of 1.5. Its size can differ from the size of the final number because
the steps also add offsets.

Collatz's requested `temporal.clock` value includes `homogeneous_growth`, with exact
`growths=H`, `halvings=D`, `radix=10` and
`homogeneous_radix_order=floor(H log10(3) - D log10(2))`.
Antihydra's requested `arithmetic.mahler` associated action uses the same fields with
`H=D=R`, derived from its admitted return extent. This is the homogeneous
multiplier's radix order, not the endpoint's digit width or a safety result;
source offsets, caps and existing clock meanings remain separate.
These projections use certified rational bounds, and a precision/work refusal
never returns an approximate result. Digit-only and metrics-only queries do
not request them. There is no growth-word selector.

The physical Collatz `temporal.clock` packet also includes `width_tape`. When the
admitted run or exact cycle already supplies its width walk, this reports
binary (`radix=2`) source/target widths and the relative displacement and
prefix extrema in `blank`. It is `null` when an applied macro has no retained
width-walk certificate. Reading it never starts another trajectory or tape
compiler. It is not a complete carry tape or a decimal-width projection.


## Typed Python queries

Use `NumberCompiler.project(query)` for lazy projection, `nth(query, max_bits=...)`
for bounded integer output, and `project_digit(query, coordinate)` for a single
radix digit. Coordinates follow the selected family's existing radix convention.
The exported frozen query records carry only execution parameters; event and
certificate-verification requests are separate variants. Optional observations
and compact-index presentation do not become mathematical query coordinates.

```python
from number_compiler import CollatzTermQuery, NumberCompiler

compiler = NumberCompiler()
query = CollatzTermQuery(8, seed=27, radix=2)
assert compiler.nth(query) == 71
assert compiler.project_digit(query, 0) == 1
```

For `2rev10` and `5rev10`, `compiler.project(query).read_digit_band(start,
count)` returns a tuple of physical decimal digits, starting at the
zero-based units coordinate `start` and proceeding toward the most
significant digit. The `2rev10` CLI accepts a single digit coordinate
through `--info spatial.stencil --spatial-stencil-position`.
[Source-issued digit bands](research/rev10.md#source-issued-digit-bands)
describes when these queries can avoid building the output word.

`Xor2Rev8TermQuery` and `Xor3Rev8TermQuery` read octal coordinates. For
example, these calls return the units digit and the first four digits of
the seed-1 `xor3rev8` orbit at tick \(10^{100}\).

```python
from number_compiler import NumberCompiler, Xor3Rev8TermQuery

term = NumberCompiler().project(Xor3Rev8TermQuery(10**100, seed=1))
assert term.digit(0) == 3
assert term.read_digit_band(0, 4) == (3, 0, 0, 0)
```

Projected Comma terms also accept `read_digit_band(start, count)` in
units-first order. A band extends with zeros beyond the term's width.
The ordinary decimal CLI uses a source-issued run where available.
Other bases use the exact conversion. To enable the factored first-wrap
readout for ordinary integer digit and band requests, set
`NUMBER_COMPILER_ENABLE_COMMA_RATIONAL=1` before using the Python term
owner.
[Decimal readout scope and guards](research/comma.md#decimal-digits-from-a-checked-cut).

The family registry supplies parser options, capability documentation and lazy
execution/observation adapters. Help does not import family engines. Query
constructors reject invalid external integers, including Booleans; cache admission
still checks source, generation, budget and consumer authority. JSON serialization
copies demanded packets, preserves null measurements and encodes oversized integers
exactly. Compact indices replace only explicitly declared index fields.

For binary or ternary reverse/add, select the modular endpoint explicitly
to query the residue and physical width without rendering the integer.

```sh
number-compiler reverse-add --base 2 --seed 22 --nth-power10 80 --no-value --info arithmetic.modular --arithmetic-modular-kind endpoint --modulus 1000003 --format json
```

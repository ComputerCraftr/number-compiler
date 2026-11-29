# Production carry transfers and exact proof oracles

This is the v4 representation-release record. [Early canonical lookup and metrics schema 3](EARLY_CANONICAL_LOOKUP.md) records the subsequent early-evaluation cache changes and corrected legacy accounting. Its v5 results preserve the older measurements below.

The old packed carry cut was a lossless slab encoding, and the old tape-valued carry action retained both exact emitted rows. Neither is a production transfer summary. The previous audit excluded their use by the primary point adapter but did not remove the callable legacy engine from the production namespace. It also missed a temporary carry memo that could hold an entire small future row.

## Representation changes

The exact reverse spacetime engine, slab, packed cut, affine offsets, forcing occurrences, and reset/tape analysis now live under `number_compiler.proof`. Production modules do not import that namespace, including through local or literal dynamic imports. The package root no longer exports the old reverse forcing or tape-analysis types.

Reference callers must explicitly enter `proof.exact_oracle()`. Oracle constructors and operations reject calls outside that scope and reject calls from point/width observers even when an oracle scope was already active. Raw slab round-trip tests are retained as proof tests; they are no longer production quotient tests.

`CarryActionQuotientArena` in the production package now interns finite boundary functions. A pair coefficient induces `CONST0`, `ID`, or `CONST1`. A complete interval effect contains its forward and reflected boundary functions plus a reset count capped at two. These form seven canonical classes. Spatial composition operates on scoped `TransferSummaryID` handles, and each retained interval summary contains one such ID and geometry. The arena has no source-word cache, output tape, slab packing, `project_span()`, or row inverse. It is used directly by the lazy reverse evaluator.

The evaluator retains summaries of disjoint two-cell intervals. It does not retain one output carry per coordinate or overlapping prefixes that recover a carry row. During a query, each active stage has at most two directional carry cursors, with at most `2H` cursors in total; the decimal limit is 40, independent of spatial width. Ambiguous interior queries return to the symbolic program and refine bounded residues only as needed. This replaces the previous coordinate-indexed temporary carry memo.

The output-complete stage/offset program remains separate from the transfer summary. Interior digits are queries against that program. Exact original input and explicitly requested endpoint output have separate representation roles.

Lossless carry-history diagnostics have also left `CanonicalSequenceCompiler`, including its diagnostic mode. For an independent reference report, use `number_compiler.proof.sequence_diagnostics.with_carry_diagnostics(compilation)` inside an oracle scope. This returns a new report without warming or changing the production compilation cache.

## What the non-invertibility test means

Different coefficient words and different emitted carry histories must share the same boundary-transfer ID. Tests check complete collections of interval summaries as well as individual aliases, and verify all 343 associativity cases for the seven classes. For example, coefficient words `(9, 10, 10, 9)` and `(10, 9, 9, 10)` emit different decimal carry histories but have identical collections of complete interval-summary IDs. A production summary has no raw-row reconstruction method.

This assertion applies to the transfer image. The retained original source and executable program can recompute history; that follows from exactness. They must not eagerly evaluate or store that history as slab symbols, carry-output tapes, or a cache of carry values at every coordinate.

Finite spatial transfer equivalence remains distinct from a source-independent, output-complete temporal closure theorem. Nonlinear branch discovery may still be O(N); no logarithmic cold-execution claim is enabled by this change.

## Validation

The historical v4 selection and full test suite passed, as did Ruff and strict
mypy. Adversarial checks covered proof-oracle scope, foreign scoped IDs,
source authority, publication and retained-store ownership. The result does
not establish output-complete temporal closure.

## Cold measurements

The historical resource matrix checked outputs against independent scalar oracles and reconciled ownership. The seven interval effects describe a spatial transfer, and their class count is not a temporal closure bound. Reverse branch discovery still grew with the sampled horizon.

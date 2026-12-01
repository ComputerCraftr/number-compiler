> **Historical pre-bounded-cutover report.** The generic macro/residual counts below document earlier bugs and optimizations. The [state and action growth report](HASHLIFE_STATE_ACTION_GROWTH_RESULTS.md) and [metrics integrity report](HASHLIFE_METRICS_INTEGRITY_RESULTS.md) describe later measurements.

# HashLife semantic-action follow-up — v0.59.9

This report records the semantic-action changes made after the v0.59.9
recursive HashLife checkpoint. The subsequent
metrics-integrity audit found additional reporting/accounting defects; therefore
**macro request/miss comparisons below remain valid, while the old total
retained-cache figures are superseded by the [metrics integrity report](HASHLIFE_METRICS_INTEGRITY_RESULTS.md).**

## Changes

1. `ComposedBlockEffect.canonical_key` is constructed once with the immutable
   temporal DAG node instead of recursively rebuilding the nested effect key on
   every macro lookup.
2. A complete partition carrier may advertise one structural higher lift only
   when its domain came from a complete extensional child. Physical Collatz T^4
   closes on exact 50/90 opposite-boundary domains, so T^8 stays an exact
   partition/bimachine carrier and T^16 is the first recursive HashLife layer.
3. The lifted partition compiler consumes child-owned symbolic output selector
   rows and does not re-probe composed children through scalar runtime `emit`.
4. Reverse/add is not forced through the Collatz lift. Its T^4 reached state
   space is much larger; its remaining T^8+ work needs a stronger exact symbolic
   transduction/action representation rather than an ID alias table.

## N=256 action-layer comparison that remains valid

The recorded Collatz N=256 comparison reduced macro requests by 41.4% and
macro misses by 42.5% after complete child domains were admitted. Reverse/add
retained its original first recursive layer. The earlier retained-cache memory
comparison used incomplete accounting and cannot support a memory-reduction
claim. The [metrics integrity record](HASHLIFE_METRICS_INTEGRITY_RESULTS.md)
explains the corrected ownership and compiler/query accounting.

## Compiler/query split after the metrics repair

The corrected accounting separates exact compiler preparation from memos
created by the query. No compiler scalar probe was retained as a query result.

## Corrected current scaling

The bounded checkpoint did not establish logarithmic first-use execution.
Lower macro work did not itself prove reduced total retained memory or
source-independent temporal closure.

## Verification

The historical focused reverse/add, Collatz and cache-integrity selection
passed. Its scope did not include a complete repository release gate.

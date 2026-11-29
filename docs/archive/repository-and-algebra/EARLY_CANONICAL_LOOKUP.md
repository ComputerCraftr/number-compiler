# Early canonical lookup and metrics schema 3

The v4 implementation still had two distinct problems. Legacy spatial counters counted exact-source occurrences while omitting retained range bindings, and the legacy total added node counts to container slots that already included node-array entries. The broad temporal total also omitted application programs. Separately, a known interval composition could evaluate its component functions before its output interner found a duplicate.

## Reporting contract

Schema 3 reports the actual retained inventory in separate units:

| Field | Meaning |
|---|---|
| `cache_slots` | Slots in registered containers, including node arrays and memo/interner maps. |
| `source_payload_nodes` | Original-source records and source geometry nodes. |
| `temporal_program_nodes` | Compiler and application program nodes. |
| `canonical_transfer_nodes` | Interned finite transfer nodes and complete interval effects. |
| `spatial_occurrence_bindings` | Range, view, and result bindings, including bindings that reference existing nodes. |
| `spatial_binding_nodes` | Allocated records belonging to those bindings. |
| `finite_port_state_nodes` | Explicit finite-interface state records. |
| `exact_endpoint_nodes` | Explicitly lowered endpoint records. |
| `other_retained_nodes` | Independently counted records with other inventory roles. |

The node categories reconcile with `resource_observed_nodes`. They are not added to `cache_slots`. These are logical storage counts, not byte-accurate Python memory measurements.

Legacy fields now follow this contract. `total_hashlife_retained_entries` equals `cache_slots`. `temporal_description_nodes` includes compiler and application programs. `spatial_occurrence_description_nodes` includes allocated spatial bindings and canonical transfer nodes. Exact tile counters continue to count exact tiles; they are not totals for all spatial storage. `seed_application_temporal_state_nodes` is zero because the symbolic path has no separate exact temporal-state records; observed carry-effect classes are reported as spatial classes.

`transfer_summary_nodes` is now an alias for canonical transfer nodes. Its old value mixed range bindings with canonical functions. A comparison with the old v4 field must therefore use **new spatial binding nodes plus new canonical transfer nodes**. Reclassification alone is not a memory optimization.

Some compatibility fields have a narrower historical meaning and are **retired for the lazy execution path**, rather than aliases for its resources:

| Retired fields, including forwarded `hashlife_` prefixes | Current measurement |
|---|---|
| `finite_action_unique`, `finite_action_retained_entries`, `finite_action_*_hits` | The old finite tile/bimachine action arena. Use `canonical_transfer_nodes`, `spatial_interval_action_classes`, and the inventory for current finite actions. |
| `boundary_cache_entries`, `boundary_cache_hits`, `boundary_requests` | The old exact-boundary cache. Use `spatial_occurrence_bindings`, `summary_cache_hits`, and the family-specific lookup counters. |
| `section_*`, `leaf_word_*`, `high_level_tile_*`, `spacetime_*` | The removed exact tile/slab execution routes. Their zeros do not describe current program or transfer-summary work. |

The old `bounded_application_temporal_state_classes` label still forwards local carry classes: observed interval effects for reverse/add, or the three carry states for Collatz. It does not identify a temporal quotient. Use `spatial_interval_action_classes` for the reverse interval population. Likewise, `bounded_application_temporal_action_classes` describes syntax/program nodes; use `application_program_nodes`. These names are retained for compatibility, with this explicit scope. Neither the retired zero counters nor a bounded spatial class count is evidence of logarithmic execution.

## Lookup before evaluation

`CarryIntervalCompositionKey` contains validated scoped input IDs and the port. The interval arena checks that key before invoking either component composition or output interning. Aliased input histories therefore reuse the same composition entry without recomputing its effect. The three one-symbol carry functions induce seven complete spatial interval classes; an exhaustive test evaluates each of their 49 input pairs once and verifies that replay performs no new composition evaluation.

Reverse range lookup canonicalizes even-width interval coordinates modulo reflection before evaluating coefficients. Reflection swaps the complete effect's forward and backward functions and preserves its capped reset observation. Only one binding is retained for a mirrored pair of aligned intervals. Odd-width reflection does not preserve the disjoint two-cell grid, so those intervals keep their original alignment. Warm interval scans also check retained IDs before requesting coefficients.

Reflection and finite literals have their own scoped-ID lookups before constructing an effect descriptor. Self-symmetric reflection is an identity shortcut and is counted separately from a memo hit. The counters satisfy `literal requests = hits + evaluations` and `reflection requests = cache hits + identity hits + evaluations`; output-interner hits cannot inflate those early-hit counters.

Collatz `mul3_summary()` now checks the scoped program ID and extent before streaming the program. Its evictable memo retains a complete three-carry transfer summary: exit carries and first/last nonzero coordinates. It retains no emitted bits, tail integer, or affine offset. Extending a request from eight to nine events reuses eight existing summaries and evaluates one new summary. This adds bounded summary records to cold retention in exchange for avoiding repeated scans.

The work counters distinguish lookup requests, early hits, evaluations, and output-interner hits. Foreign handles are validated before warm lookup. Eviction releases memo slots while preserving live canonical IDs. Tests poison coefficient evaluation, component composition, output interning, or the Collatz stream to verify that known early hits bypass the corresponding work.

## Limits

Canonical input identity is available before evaluation when it follows from existing program IDs, complete transfer IDs, or a proved coordinate symmetry. The first evaluation of an unknown nonlinear effect still requires discovery. Seven spatial effect classes do not prove that different output-complete temporal programs have identical successors.

Cold reverse branch discovery and application-program retention remain linear in the requested generation. Spatial occurrence bindings still grow across generations, even after reflection reduces their number. No logarithmic cold-execution claim is enabled.

## Validation and measurements

The historical test suite, adversarial selection, Ruff and strict typing passed
on the recorded checkpoint. Early-lookup regressions covered all 49 pairs of
complete interval classes, reflection, source ownership and eviction.

## Cold measurements

For the sampled reverse/add request, early lookup reduced retained bindings
and repeated descriptor construction. The measurements overlapped other
validation, so they did not establish a wall-time speedup. Bounded Collatz
summary retention increased to support repeated-view and extended-event reuse.
The summary remained source-bound rather than an extensional temporal action.
The cold reverse path still had linear branch discovery in the sampled range.

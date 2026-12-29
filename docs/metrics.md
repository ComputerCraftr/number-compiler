# Metrics reference

[Read a packet](#reading-a-metrics-packet) · [Schema 9](#metrics-schema-9) · [Growth and gain](#homogeneous-growth-and-canonical-gain-reuse) · [Radix sources](#source-bound-radix-integration) · [Harmonic banks](#finite-open-harmonic-banks)

## Reading a metrics packet

A result and its work report answer different questions. A digit is part
of the result. The number of rows the compiler opened to find it is a
work count. A cached result can report zero opened rows when the owner
actually measured that work.

The [production reporting inventory](reporting-inventory.md) maps CLI and
Python field groups to their producers, units and lifetimes.

The CLI observation namespace uses `--info temporal` for a request-context
snapshot and `temporal.*`, `spatial.*`, `arithmetic.*`, `safety.*` and
`number-theory.*` for explicit detail demands. Metrics packets use schema 9.
Counter names are declared once in resource-domain modules; reports serialize
the same keys. Border packets carry a typed cycle/path projection, entry phase
and derived display label. Labels do not identify cached actions, and an
8-entry display does not authorize a source admitted only at digit 9.

## Projection and OEIS reporting inventory

The descriptor fields are snapshots made when a term is projected. Their
Python and CLI records contain only fields applicable to the family. Runtime
measurements are collected separately from the existing owner after requested
work. The obsolete descriptor `raw_squarings` has been removed. Certificate
fields report their separately sourced construction and specialization work.

| Public fields | Owner and meaning | Lifecycle and classification |
| --- | --- | --- |
| `family`, `index` | CLI query context, family identifier and requested coordinate | Query identity, contract |
| `kind`, `index_unit`, `status` | CLI query context, observation identity, coordinate unit and availability | Query result, contract |
| `construction_steps` | Family projection adapter, construction operations in that adapter's own unit | Descriptor snapshot, live work where instrumented. The accompanying `construction_steps_scope` identifies descriptor construction. Adapters without a construction counter omit the field. It does not count later physical execution. |
| `projection_work` | Family projection adapter's measured projection work | Descriptor snapshot, measured for prime selection and omitted where the adapter has no counter |
| `descriptor_nodes`, `descriptor_bits` | Family projection adapter's node and bit extent of the projected descriptor | Descriptor snapshot, structural measurement |
| `width` | Family projection adapter's width or symbolic bound, with its family-specific extent | Descriptor snapshot, contract. Unavailable values are omitted from JSON. |
| `prime_block_compilations`, `prime_max_block_length`, `prime_dag_states`, `prime_cache_hits` | Prime selection owner, compilations, maximum block length, DAG states and local hits | Prime request before owner disposal, live work. Omitted for other families. |
| `prime_factor_stages`, `prime_discovery_queries`, `prime_peak_pending_frames`, `prime_retained_entries` | Prime selection owner, stages, queries, peak frames and retained entries | Prime request before disposal, live work. Omitted for other families. |
| `prime_arithmetic_bit_work`, `prime_parent_gap_positions_materialized` | Prime selection owner, operand-bit work and materialized gap positions | Prime request before disposal, live work. Omitted for other families. |
| `prime_admission_work`, `prime_scheduler_work`, `prime_scheduler_peak_entries` | Prime selection owner, admission operations, scheduler work and peak entries | Prime request before disposal, live work. Omitted for other families. |
| `prime_scheduler_counters` | Prime selection owner's named scheduler counters | Prime request before disposal, live work. Omitted for other families. |
| `prime_native_work`, `prime_native_peak_rows` | Native balanced-count owner, native budget units and peak live rows | Prime request before disposal. Omitted without native execution. Separate from successor scheduler work and peak entries. |
| `prime_birth_innovation_collapses`, `prime_birth_innovation_stages` | Prime selection owner's measured collapse and stage counts | Prime request before disposal, live work. Omitted for other families. |
| `shared_cache_hits`, `shared_cache_misses`, `shared_cache_entries`, `shared_cache_bytes`, `shared_cache_evictions`, `shared_cache_bypasses`, `shared_cache_publications` | Prime selection owner's process-cache lease statistics, measured in events, retained entries or bytes | Prime request before disposal. Omitted where the family adapter supplies no lease measurements. |
| `descriptor_reporting.field_reads`, `descriptor_reporting.counter_items_copied` | CLI serializer, fields inspected and prime scheduler entries copied | Reporting work for this snapshot. The latter is omitted when prime scheduler counters are unavailable. |
| `metrics_scope`, `construction_steps_scope`, `projection_work_scope`, `prime_scheduler_metrics_scope`, `execution_metrics_scope`, `process_cache_scope` | CLI serializer, units of ownership and lifecycle for the adjoining fields | Static contract labels, never work counters |
| `execution_metrics` | Existing family ledger, collected without issuing an action | Query-ledger snapshot, live work and resource state. Omitted when no ledger exists. |
| `process_cache` | Existing process-cache snapshot | Process aggregate, not attributable to one query. Omitted when no cache exists. |
| `source_work` | Direct OEIS source owner's existing ledger counters | Query-local event, physical tick or owner-specific unit identified by each counter name. Only emitted for requested direct-route metrics. |

The unwritten `prime_request_allocations` field is removed.
`prime_retained_entries` reports live items at the snapshot. A prime query with `--no-value --info metrics` returns a
request snapshot without running selection merely to populate the report.

All registered OEIS commands accept `--info metrics`. Fixed-source term
routes use their normal family owner. The two multiply-then-reverse routes
report work for the live term before division. A000351 reports its direct
row source, A006577 reports its first-hit source, and A000720 reports prime
prefix-count ledger work. The explicit A000225 zero boundary has no measured
owner and reports `execution_metrics_scope: unavailable_for_this_boundary`.
No observation is issued solely to populate these fields.

## Metrics schema 8

Schema 8 is historical. Version 9 removes unwritten counters and omits inactive
family and execution lanes. Consumers should branch on the report's
`schema_version`, use `PrimeProjectionMetrics` and
`PoweredProjectionMetrics` for family-specific Python measurements, and
read certificate squaring work from the certificate fields. Ordinary value
envelopes keep their existing format.

## Metrics schema 9

The CLI's `--info metrics` emits a compact `execution_metrics` object with
`schema_version: 9`. The detailed Python ledger report remains available to
probes; its `metrics_schema_version` is also 9.

- `application` and `projection` keep separate reuse populations.
  Family source actions are reported in their source-owned lanes.
- `construction` reports scheduler operations; finite source discovery is
  reported separately under `family_work`.
- `construction.five_reverse_work` separates `portable_attempted_ticks` and
  `native_represented_ticks` from `packed_executed_pairs` and
  `packed_logical_digit_reads`. The last count describes represented decimal
  digit reads, while packed pairs are executed word operations. Missing
  counters are omitted from the work list.
- `comma.decimal_*` separates a checked readout admission, reuse of its
  lease-bound layout, packed collar reads, newly evaluated affine bands,
  retained affine word hits, and digits emitted by the decimal renderer.
  The factored Entry counters distinguish admission, compact words,
  words evaluated with the carry gate, actual remainder comparisons,
  and sector refusals. A cache hit issues no new cut or modular phase.
  `comma.writer_completions` remains the scalar endpoint work counter.
- `construction.xor_rev8_work` reports the work the selected octal read
  performs. `cartier_compiled_sections` counts sections evaluated when
  generating the transition graph. `cartier_section_transitions` counts
  the distinct transitions used at each level of a digit or band read.
  `translation_source_digits` counts motif digits checked at admission,
  and `translation_motif_digit_reads` counts motif digits read for output.
  `literal_steps` counts executed integer fallback ticks.
  `spatial_paired_columns` counts columns explicitly paired when preparing
  the representative words of a spatial row. `spatial_physical_rows`
  counts every row advanced this way, even when its interior stays
  compressed. `spatial_summary_builds` counts newly checked carry
  actions and `spatial_summary_hits` counts reused actions.
  `spatial_repeat_carry_rows` counts the incoming carry cases processed
  for repeated blocks.
- `construction.reflected_strip_work` separates source admission
  (`guard_nodes`, `guard_interval_visits` or `guard_source_digits`)
  from fulfilled `digit_hits` and `band_hits`. `band_digits` counts
  emitted digits, including single-defect bands. Defect admissions and
  hits have their own counters, distinct from the finite kernel transitions,
  ordered joins and interval visits needed to issue that action.
- `observations.reverse_q19_dyadic_zero_source_reads` counts direct
  residue reads for the decimal seed-zero fixed point.
- `family_work.finite_block_*` separates finite-cylinder lookups, hits, misses,
  publications, evictions and cold arithmetic (atoms and transitions) from
  action interning and the outer balanced-effect memo. These are read-only
  counters shared by Collatz and Antihydra; Mahler consumes the latter's support.
  Repeated finite-cylinder hits do not certify a temporal pumping theorem.
- `family_work.guarded_template_*` counts query-local exact guarded-action
  lookups, hits, misses, publications and capacity bypasses. These are separate
  from source-occurrence and innovation-observer reuse. A template hit still
  requires the receiving source's cylinder and physical-duration admission;
  it does not transfer another source's endpoint. Unused owners are omitted.
- `family_work.guarded_prefix_*` separates consumed macro requests, root and
  interval candidates, arithmetic operand bits, new root-checkpoint publications
  and budget bypasses. Interior interval joins retain the occurrence owner's
  counters; deriving a checkpoint is construction work, not an applied hit.
- `family_work.root_checkpoint_work` lists measured checkpoint construction
  counters from ordinary runs and D8 blocks: candidate/publication counts,
  bounded D8 transitions, frame materializations, operand-bit work and budget
  bypasses. Missing counters are omitted. These are auxiliary construction
  costs, not occurrence hits or represented transitions.
- `family_work.border_return_work` reports measured border selector checks,
  valuations and operand-bit work, together with separately named represented
  zero-tail symbols and admitted exit/reentry counts. Candidate work includes
  rejected attempts; represented symbols are not an execution-work estimate.
- Detailed ledger counters prefixed `collatz_physical_unified_skew_repeat_guard_`
  measure actual guard checks, operand bits, admissions and refusals.
  `collatz_physical_unified_skew_powered_actions` counts consumed repeated-word
  actions; `collatz_physical_unified_skew_additional_repetitions` is represented
  extent beyond the first word, not performed work or a cache-hit count.
- `demand` and `stream` distinguish query counts, spatial visits and emitted
  symbols. A stream visit is not a temporal jump.
- `observations` exposes measured observer work; `resources` reports entries,
  nodes, peaks and accounting status.
- Unavailable execution counters and inactive lanes are omitted. Only an
  instrumented zero is emitted as `0`. Antihydra snapshot capture leaves
  `audit_complete=false`. No bootstrap bound or constructor success is
  inferred from missing counters, cache hits or a zero primitive count.

The `macrocells` rows, when instrumented, distinguish semantic interning from
source-qualified occurrence reuse. Each instrumented lane reports lookups, misses and publications.
`exact_hits` and `transported_hits` are disjoint retrieval outcomes;
`local_hits` and `process_hits` describe the separate storage-location axis.
`applied_hits` counts only admitted records actually consumed by execution, and
`applied_parent_hits` identifies applications that bypass child construction.
`rejected_fit` records a retrieved occurrence whose physical weight does not fit
the requested remainder. `admission_rejections` records present entries rejected
before an admitted retrieval; it is neither a hit nor a miss. Instrumented
lookups partition into hits, misses and admission rejections. Older producers without these distinctions expose
`unclassified_hits`; reporting does not relabel them as exact hits. A semantic
hit does not imply that construction was skipped. `max_level` uses absolute
depth in the row's explicit `index_unit`: D8 is level 3. Collatz macrocells
count normalized symbols, whereas the public nth index counts physical ticks.
Primitive discovery increments at evaluation, including a bounded root probe
whose action is not used; it is not delayed until successful run publication.
Merges, spatial leaf visits and operand-bit work retain their own units. Missing instrumentation
is omitted; a family without this owner has no macrocell row.

Additional macrocell measurements distinguish consumed `applied_parent_hits`
from key construction (`key_operand_bits`), `cold_child_discoveries`, and
`coefficient_compositions`. `occurrence_frontier_joins` counts joins of already
observed adjacent block metadata; it is not a count of skipped transitions.
`capacity_bypasses` records optional cache admission failures, once per refused
publication or lease. For Mahler it sums the measured source-action and outer
observer lanes; Antihydra sums source-action and arithmetic-occurrence lanes.
Each lane retains its own `bypasses` total for instrumented reasons. Collatz
occurrence and Mahler outer-observer lanes additionally distinguish
`disabled_bypasses`, `policy_bypasses` and `capacity_bypasses`; disabling shared
reuse or choosing the small-action constructor does not imply a capacity
refusal. A local Collatz hit does not bypass a process lookup that was never
needed. Local occurrence root removals are counted as `evictions`. Output-region
visits, emitted digits and failed work are omitted until their owners measure
them. Reading these columns does not run a constructor or a storage audit.

The installed Comma term and fork routes use the indexed source-cycle owner. Its
`execution_metrics.comma` distinguishes bytes actually read, successful
prefix/cycle/round decodes, owner-local decoded round hits, shared authenticated
raw-block hits, completed writer calls and resolved-value hits. An unopened
indexed owner omits these fields. A measured zero after admission
can mean a block kind was unnecessary or the relevant cache was never hit.
`comma-branches` and A400003 report `comma_fork_index`. Their value queries
admit the index and the checked cycle block. They leave prefix and round
decodes at zero and omit writer completions. A metrics-only request with
`--no-value` omits the execution snapshot.

The optional `cellular` lane separates `2rev10` spatial transducer applications
and direct two-step squares from temporal HashLife
publications, cone misses and cone hits. `represented_two_step_steps` measures
the number of represented applications of the two-step rule, not executed
primitive transitions or work saved. `represented_growth_cells` counts output
growth represented by published actions, not executed seam operations.
Boundary classifications, boundary-node
visits and tile selections expose validation and spatial selection work even
when an action or cone is retrieved from a cache. Weighted carry, moment and affine port
publications count demanded observation construction. Uninstrumented fields are
omitted; the collector does not derive a count from temporal depth or render an
endpoint to fill a field.

The raw `double_reverse_periodic_bank_moore_constructions` counter counts
actual minimizer invocations, including each requested channel projection.
`double_reverse_periodic_bank_moore_output_evaluations` counts scalar channel
reads across temporal states and spatial lanes. A finite-only bank that does
not invoke the minimizer records zero constructions. These counters do not
measure label packing, source admission or all integer work and must not be
presented as total construction cost.

Shared reuse is process-local: separate CLI processes start cold. Same-process
API requests may reuse compatible admitted germs; `shared_cache=False` bypasses
that reuse and `clear_shared_cache()` invalidates it. Full-output rendering and
cold discovery remain separately charged. `process_cache` reports aggregate
process retention and reuse, explicitly labeled `process_aggregate_not_query_work`;
reading it never creates the cache or a lease. Descriptor-era `shared_cache_*`
fields describe the prime query snapshot, not these later macrocell operations.

Each `family_work` record may expose `odd_macro_work`, the measured counters
from that family's guarded odd-event constructor. It is omitted when the owner
has not instrumented that path. Selector calls, misses, macro evaluations
and operand sizes describe work; represented repetitions and return steps
describe the admitted action's extent. Neither is an occurrence-cache hit.
An evaluation counts one powered macro evaluation, not its internal coefficient
compositions; this lane does not measure those individual compositions.
Return steps are not Antihydra physical Turing-machine ticks. Physical clocks
continue to come from the independently demanded clock calculation. Reporting
these counters never runs the selector or requests that physical observation.

Collatz's `conditional_scheduler_work` reports consumed source-certified
conditional actions, represented returns, physical ticks and optional cache
publication bypasses. It is omitted before that owner records work. These counts
are not cache hits or proof-completion flags; candidate discovery and failed
attempts are charged separately by the owner.

Collatz's `mixed_clock_work` reports consumed mixed-clock actions, their
repetitions and physical ticks from the existing executor counters. A named
border-action count can be zero when this earlier powered route handles the
request. The lane is omitted when no corresponding counter was published; the
snapshot does not select a macro to populate it.

Public Python metric reports retain per-owner inventory and raw counters, but
do not initiate deep payload or ownership audits. Explicit
`collect_ledger_metrics(ledger)` remains the audit entry point; callers can use
`audit_payloads=False` to reuse only still-current audit evidence. Inventory
reporting is separate from the CLI snapshot collector, which never traverses
retained payloads.

Reverse completed-range validation counts `field_range_summary_validations`
and `field_range_summary_validation_expressions` at publication and recovery;
these are admission work, not cache hits. Explicit reverse payload audits charge
`reverse_payload_audit_identity_operand_bits` without changing execution-cache
counters or publishing semantic identities. Ordinary metric snapshots do not
perform this audit work.

Powered interface `requests`/`early_hits` measure lookups only.
`publication_requests`, successful `publications` and `late_aliases` are
separate; publishing an already-known interface is not an execution cache hit.
Reverse exact-width reuse is exposed in `observations` through
`reverse_recursive_pair_width_cache_hits`, `reverse_recursive_pair_width_cache_misses`,
`reverse_recursive_pair_width_publications`, `reverse_recursive_pair_width_descents`
and `reverse_recursive_pair_width_failures`. Lookup misses include failed searches;
publications count only completed searches. These are occurrence-bound observation
counters, not authenticated producer growth or temporal-construction savings.
Missing instrumentation is omitted. Metric snapshots do not calculate width.
Reverse terminal growth reports `reverse_recursive_terminal_reset_prefix_symbols`,
`reverse_recursive_terminal_reset_hits` and `reverse_recursive_terminal_neutral_fields`.
These measure the symmetry-based first-reset consumer; they do not include or
replace separately charged higher temporal evaluation. `reverse_recursive_direct_carry_steps`
counts actual forward digit normalization, not a removed whole-word width fold.
Final digit-stream emissions include reverse/add's terminal carry. Underlying
recursive pair-symbol visits remain separate from final output. Stream requests,
emissions, cancellations and failures are charged at consumption, including
partial streams; unavailable measurements are omitted. The separate `rendering`
record counts complete CLI render attempts, produced output digits, failures and
the bit sizes passed to integer-to-text conversion. It covers decimal conversion
that bypasses a native binary stream, without counting those two layers as the
same work. Native stream counts describe consumption at that producer boundary;
a reverse-order API adapter that first buffers the complete forward stream
therefore reports that complete native work. It does not claim that the caller
has already pulled every digit from the returned reversed iterator. CLI
converters close partially consumed native streams immediately on failure.
The legacy `bimachine_composition_certified` field checks the live registered
generic application and its ownership/lease binding. It is not an Isabelle
completion declaration or a certificate for a different family executor.


Comma metrics distinguish `cycle_rule_evaluations` (closed-form arithmetic)
from represented literal transitions, and boundary-template publications from
source-bound applications. `evaluated_transitions` counts actual scalar step
evaluations, including failed attempts; a powered application or relative cache
hit never increments it by its represented duration. `seam_predicate_check_bound` is a conservative count
of candidate checks, not an observed branch count. Streaming reports emitted
digits and peak logical workspace slots/integer bits; those bits are not a
Python heap-byte measurement. Reading metrics never constructs a macro or
verifies a certificate.

For A367620, `--no-value --info safety.certificate` reports the registered
source-cycle authority without loading the artifact. `runtime_verified`
describes admission already performed by that query, so a metadata-only request
reports false. Value requests load and validate the admitted artifact.
Digit-stream admission runs at first consumption. Resetting the shared cache
during consumption invalidates that stream before its next digit is emitted.

The macrocell `cache_scope` distinguishes `source_cylinder` application reuse
from Mahler's `complete_associated_action` memo. The latter reuses exact
consumer coefficients after the receiving image is admitted; it is not an all-level
temporal constructor or a claim of skipped source discovery.
When an admitted Mahler source occurrence supplies both its arithmetic summary
and associated action, the scope is `source_occurrence_associated_action`.
Its reuse lane reports source-action lookups and hits separately from the outer
observer memo; observer hits never count as skipped child discovery.

## Removed architectural declarations

The detailed runtime fields `bounded_temporal_runtime_cutover_complete` and
`bounded_temporal_runtime_cutover_blocker` have been removed without aliases.
They were architectural/proof declarations, not measured execution. Consumers
should check exact output, admitted image ownership, demanded-consumer work,
resource accounting and forbidden reconstruction directly. Checked refinement
status belongs to the source-fingerprinted proof inventory and build evidence.
A missing refinement theorem does not retroactively make a successful runtime
comparison a construction failure.

Mahler's `source_action` and `outer_observer` lanes are both reported when
present. The first measures admitted complete source actions; the second
measures exact associated-action retrieval, with scope
`process_complete_associated_action`. Its counters use
`mahler_hashlife_action_*`, replacing the misleading
`mahler_hashlife_occurrence_*` prefix. The action key retains every exact
constructor input and law; source seed, lift and precision are checked at
receiving-image admission rather than duplicated in this pure-action key.
An action hit is not an occurrence application or skipped child discovery;
unmeasured application and parent-hit fields are omitted. Their hits are not added.
No number of semantic interning hits or temporal depth is converted into
occurrence applications or estimated work saved.


Ordinary Antihydra digit/value requests of at least 1,024 returns consult the
same authenticated complete-source-action store as Mahler when shared caching
is enabled. Their counters use `antihydra_hashlife_source_action_*` and appear
in the Antihydra row's `source_action` lane, separate from its `occurrence` lane.
A parent hit skips cold arithmetic discovery; it does not mean a Mahler observer
was requested. No Mahler binding is published for digit-only requests. Small
and cache-bypassed digit requests leave this lane uninstrumented and omitted.

## Homogeneous growth and canonical gain reuse

Schema 9 separates Collatz canonical-gain lookup from occurrence application.
The macrocell row's `gain_local_hits` and `gain_process_hits` count retrievals of
`3^H`; they are never added to occurrence or semantic-action hits.
`gain_key_operand_bits`, `gain_construction_operand_bits`,
`gain_validation_operand_bits` and `gain_bypasses` retain their distinct costs.

`growth_readout` describes demanded exact homogeneous radix arithmetic:
work, operand bits, precision bits, refinements, exact rational cases, bounded
integer-ratio cases, identity shortcuts, memo hits,
continued-fraction requests and budget refusals. Missing instrumentation is omitted. These
are observation costs, not measurements of nonlinear source discovery or the
number of actual endpoint growth events. Metrics snapshots perform no readout.

Collatz's `collatz_physical_tape_width_compositions`,
`collatz_physical_tape_width_repeat_operations` and
`collatz_physical_tape_width_operand_bits` charge width-summary construction
alongside already admitted runs and cycles. Width displacements and extrema
are result metadata in the optional clock packet, not accumulated work
counters. An unavailable width summary does not imply a zero displacement.

The `affine_width` lane reports exact leading-bit interval decisions:
requests, operand-bit work, interval checks, precision refinements, full-precision
boundary decisions and failed work. These counters measure deciding a width
from an admitted nonnegative affine source view; they do not count source
discovery or emitted digits. A width decision refines an ambiguous interval
instead of rounding it. Uninstrumented fields are omitted, and reading this
lane never evaluates an affine view.

`macrocells[].width_projection` counts source-qualified width-summary lookups,
local/process retrievals, misses and publications. These retrievals do not count
as applying an occurrence. Collatz endpoint cylinders may transport across high
fibers, but their exact width summaries require the same high fiber.

`construction.reverse_pair_steps` counts executed pair-grammar transitions;
`construction.reverse_pair_sections` counts their newly evaluated spatial
sections. They remain visible when the higher output evaluator is unused.
Zero higher-evaluator work alone does not establish powered cold construction.

`construction.reverse_successor_rows` and `reverse_successor_spatial_bits`
measure the transient successor-width producer separately from completed
pair-grammar construction. `reverse_successor_pair_symbols` and
`reverse_successor_event_symbols` charge its pair and carry-event operands.
`reverse_successor_bootstrap_rows` counts actual rows before the carry-history
cutover; the decimal event-memory horizon is 20, rather than an eight-step
powered startup certificate.
These are executed work, not accumulated growth or represented time. A cached
width projection avoids repeating this work, but does not provide a completed
output grammar or prove a sublinear cold constructor.

`construction.reverse_successor_transport_updates` counts coefficient updates in
the live-event polynomial reconstruction. Each update includes two products, an
addition and a modular reduction; schedule, binomial and modular-power work is
not included in this counter. A spatial-row count alone does not measure that
reconstruction. Like the other optional constructor fields, it is omitted
when that owner has not run.

`macrocells[].joint_action` separately reports requested joint endpoint and
accumulator-action reuse. It reads the existing `*_hashlife_joint_*` counters;
retrieval, transported admission and consumed application remain distinct.
It never adds these hits to endpoint-only occurrence or semantic interning
hits. Uninstrumented fields are omitted, and reporting performs no joint
construction or accumulator observation.

`macrocells[].mixed_action` reports complete guarded periodic actions separately
from dyadic joint-action reuse. `retrieved` means a process record was found;
`admitted` means its receiving source and requested extent passed validation;
`applied_hits` increments only after demanded consumers accept that action.
Each retrieved record is a bounded bucket of at most eight complete actions.
`inapplicable` and `rejected_fit` count rejected candidates, so they can exceed
the number of retrieved buckets. Admission and applied-hit counts are per
lookup. `publications` counts changed buckets that retain the new action;
duplicates and capacity-pruned candidates do not increment it. Larger admitted
actions are considered before smaller ones.
`root_tail_rejections` counts source-compatible candidates that leave more than
the root route's bounded remainder. That check precedes action restoration and
does not count as an admitted or applied hit. A low-bit index collision alone
cannot produce this refusal: the complete source cylinder must match.
Key, payload and validation operand-bit counts measure their respective work;
they do not estimate work saved. These fields are snapshot-only and are omitted
when the owner was not instrumented.

## Source-bound radix integration

`collatz_sparse_carry_work` counts native calls and tested subgroup
phases for the packed sparse carry observation. Native and Python phases
are separate. The counters represent subgroup tests.

`double_reverse_binary_shift_primitives` counts executed bounded binary-shift
primitives. They do not increment `double_reverse_spatial_transducer_applications`;
that counter continues to count the actual compressed decimal transducer path.
`double_reverse_periodic_bank_pointed_reuse` counts final pair results consumed
from an admitted temporal bank. The legacy-named Collatz cross-family counters
track source-closed guard construction, consumed temporal powers, refusals and
explicitly demanded radix ports separately; their serialized names remain stable.
A finite residue or spectral observation is not a cache hit or a proof-completion
flag.

`reverse_radix19_cochain_node_visits` and
`reverse_radix19_cochain_compositions` charge the source grammar fold itself.
They are construction/observation work, separate from occurrence validation hits.
Joint ordinary-power ports resolve one widest source and project all requested
carry/borrow channels from its tape; the source growth value is not counted again
as work for each channel.

## Finite open harmonic banks

The `double_reverse_open_ring_source_ports` counter records source inlet ports
actually selected for a finite open bank. `double_reverse_open_ring_window_publications`
counts published source windows; `double_reverse_open_ring_moore_publications`
counts successful minimized input-driven publications. These are not cache hits.
`double_reverse_open_ring_guard_refusals` records failed optional admission.
An observed inlet motif never grants authority beyond its certified horizon.
The `temporal.open-ring` packet is a demanded observer; metrics-only requests
do not build it. Execution metrics use schema 9.

Reverse finite-ring work is recorded separately as
`reverse_q19_temporal_ring_constraint_cells`,
`reverse_q19_temporal_ring_propagation_rounds`, and
`reverse_q19_temporal_ring_output_lane_visits`.
`reverse_q19_temporal_ring_failures` includes failed guarded construction.
Reading an already-published packet does not count those operations again.
These finite-ring counters are exposed under
`execution_metrics.observations`, and omitted when the corresponding owner
has not performed that work. Publication counts increase after consistency
validation; guard refusals do not count as publications or cache hits.

Birth-centered 2rev10 demands have separate `double_reverse_birth_layer_*`
counts for inward source-port reads, local strip steps, conditional model
states, finite-induction row comparisons, successful publications and refusals.
`double_reverse_birth_layer_induction_rows` increases as retained source rows
are compared; serializing the resulting witness does not repeat that work.
`double_reverse_birth_layer_period_comparisons` counts actual symbol comparisons
in the shared linear finite-period search. One comparison can inspect a
structured symbol; it is not a count of machine instructions or integer bits.
These count executed work;
a reported physical return period is not a cache-hit count. The counters are omitted
until the birth-layer owner is demanded. Scratch space is reserved through
the existing ledger and released on both successful and failed construction.

Optional reverse width relations report `reverse_q19_border_width_*` requests,
refusals, visited/discovered states, edges, composition pairs and allocated
relation cells. Cell allocations are cumulative work, not retained bytes.
`reverse_q19_directed_diagonal_inlet_visits` counts selected growth inputs;
`reverse_q19_inward_symmetric_filter_value_visits` counts candidate checks.
None of these observers runs merely because metrics were requested.

Collatz two-sided continuation and demanded radix-six coverage report
`collatz_two_sided_cylinder_constructions`,
`collatz_two_sided_cylinder_operand_bits`,
`collatz_radix6_coverage_evaluations`, and
`collatz_radix6_coverage_operand_bits` under `execution_metrics.observations`.
Construction counts are successful immutable cylinder publications; coverage
evaluations include valid requests that cannot certify a common width.
Operand-bit counters sum the integer operand lengths at instrumented sites,
including unsuccessful work. They are neither elapsed time nor cache hits.
Unobserved owners are omitted, and reading metrics performs no cylinder work.

Demanded `2rev10` packed projections separate actual packed-row steps and operand
bits from `double_reverse_pointed_ring_stencil_cells`, which is the equivalent
number of scalar stencil cells. The latter is not an executed-operation count.
Overlapping causal windows share their source reads; disjoint windows do not
charge or evaluate the intervening gap. Work completed before a failed endpoint
check remains charged. Periodic motif steps count completed discovery rows;
motif cell evaluations also include independent selected-lineage checks.
Affine ports count actual carry reads, while affine logical ports describe the
represented powered word. None of these counters proves unrestricted temporal
closure or process-cache reuse.

`collatz_pointed_pair_certificate_reuses` counts consumption of an already-issued
pointed pair by the adjacent guarded-port join after authority and source checks.
It measures an avoided second pointed-certificate construction, not a new macro
application or a claim that a larger successor action was cached.

The Q19 native receipt uses `native_pair_table_peak_bytes` and
`native_pair_tile_peak_bytes` for the maximum reported footprint across
native calls. The earlier `native_pair_table_bytes` summed per-call peaks
and has been retired. Consumers should migrate to the peak field rather than
interpret the old sum as either retained memory or total allocation.
`native_pair_states` counts newly interned native automaton states, and
`native_pair_births` counts physical width births. These measurements retain
their distinct units.

Python callers can use `ProjectedNumberTerm.execution_metrics()` for the same
read-only owner snapshot used by CLI `execution_metrics`. It returns `None`
when the projected term has no instrumented execution ledger. Snapshotting does
not materialize a term or run a resource inventory. The descriptor returned by
`term.metrics` keeps its projection-time scope.

Prime request-local cache event counters are zero when no cache operation was
performed. Retained cache entries and bytes are unavailable when there is no
lease to inspect and are omitted from JSON.

The 2rev10 packed frontier reports its live high-water as
`double_reverse_c0_packed_peak_live_bits`. The old
`double_reverse_c0_packed_live_bits` summed repeated readings and has been
retired. Quartet, pair and cell counters record completed work even when a
later guard refuses the request.

The 5rev10 source separates `five_reverse_portable_attempted_ticks`, which
counts attempted physical ticks in the portable scalar and packed paths,
from `five_reverse_native_represented_ticks`, which counts the physical span
of successful native actions. The former `five_reverse_exact_steps` mixed
these units and has been retired. The `construction.native_reverse_work`
snapshot reports the published native diagonal, dense, pair, macro and
Cartier work counters under their source-owned names. An absent counter
means that its owner did not publish a measurement.

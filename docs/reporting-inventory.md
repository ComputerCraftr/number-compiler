# Production reporting inventory

## How to read the inventory

This inventory follows fields from the public CLI and Python API to their
producer. Names in one row share an owner, unit and lifecycle. A field can
describe exact query geometry, a checked capability, performed work, or an
unavailable measurement. For example, a digit's position describes the
request, while the number of opened rows measures work. A receipt can carry historical issuance work. A
snapshot of an existing owner carries its cumulative measurements at the time
it is read. The detailed ledger and the process cache use separate scopes.
[Metrics field reference](metrics.md) · [CLI observation catalog](cli.md#output-and-observations)

## Shared output and sequence compilers

| Public field or field group | Producer | Meaning and unit | Lifecycle and classification |
| --- | --- | --- | --- |
| Result `family`, `index`, `index_unit`, `output_base` | CLI query/result adapter | Command identity, public coordinate, coordinate unit and requested base | Query contract. An OEIS route preserves the public coordinate even when its source tick or rank differs. |
| `value`, `info`, `error` | CLI response and requested observers | Rendered exact value or symbolic expression, demanded observations, unresolved boundary payload | Per response. Null value can mean suppressed output or refusal. A boundary error carries a code, reason, requested index and certified limit where known. |
| Observation `kind`, `status`, `reason`, `view`, `scopes` | Registered adapter and observation publisher | View identity, availability, declared scope, refusal reason | Per packet. Evidence that is unavailable is distinct from an omitted observation. Metadata and view names do not measure execution. |
| `first_generation`, `searched_through` | First palindrome selector | First positive physical tick or no hit, and inclusive searched extent | Per bounded search, exact result with a nullable hit. |
| `RadixTermMetrics.index/radix/width`, `word_nodes`, `word_description_bits`, `formula_nodes`, `formula_description_bits` | Sequence-term constructors | Source coordinate, radix, represented width and encoded representation sizes | Compilation snapshot. Representation counts measure the corresponding descriptor, including zero retained nodes where no such descriptor was built. |
| `RadixTermMetrics.runs`, `value`, `primary_jet`, `factored_projection` | Same sequence-term constructors | Run count, optional integer, requested jet and requested quotient | Formula-only compilation has no run encoding, so `runs` is null. Symbolic and diagnostic source views retain their own encodings, bounds and evidence. |
| `live_rows_average`, `live_rows_max`, `live_carry_bits_ratio`, `carry_reset_max_bits` | Developer carry-history diagnostic | Live row count/ratio and reset description bits | Separate developer-only record returned by the diagnostic. Production compilation has no carry-history fields. |
| `growths`, `growth_state_classes`, `growth_state_max_bits` | Reverse/add compilation | Width differences, distinct checked boundary states and their maximum description bits | Derived or measured on the compiled source. They describe finite boundary observations. |
| `operator_nodes`, `finite_kernel_*`, `left/right_boundary_residuals`, `leaf_effect_*_cache_entries` | Stateless base, digit normalizer, finite kernel and Collatz physical block effects | Operator cardinality, finite table states/bytes and owned cache inventory | Per immutable effect. The stateless effects own no residual or output caches. Their zero values describe the empty local inventory and do not measure scheduler cache work. |
| `quotient_classes`, `quotient_state_bits`, `stable_image_states`, `image_depth_classes`, `target_depth`, `moore_equals_image_depth` | Special-number certificate owner | Proved quotient cardinalities, description bits and target clock depth | Evidence geometry, issued only on a matching checked depth result. Other certificates leave the shape null. |
| `construction_raw_squarings`, `specialization_raw_squarings` | Special-number certificate owner | Explicit candidate-residue squarings during source acquisition and specialization | Certificate issuance. F4 uses 0 for the checked anchor or 11 for its acquisition check. F6 records 17 on the joint character receipt. Its independent annihilator check costs 61. A cached certificate preserves the issuance receipt. These are distinct from general ring multiplications, bounded counter windows and descriptor work. |
| `certificate_report_version`, `carrier_enumeration`, `scalable_construction`, `certificate_squaring_scope` | Special-number certificate owner | Version 3, declared carrier strategy and explicit-squaring scope | Certificate contract. `carrier_enumeration=not-performed` identifies the checked construction strategy. |
| `source_counter_windows`, `terminal_pullbacks` | Bounded Fermat counter and terminal-threshold owners | Complete source windows and terminal pullback requests | Live issuer work in separate units for the issuing path. |
| `character_replay` | [M11 norm-one certificate verifier](../src/number_compiler/sequences/power_numbers/mersenne_character.py) | Projection precision and bytes decoded, weighted rows, signed product rows, distinct norms checked, quadratic ring products and Jacobi checks | Certificate issuance. Reused certificates retain their original work. Optional factor probes carry their own counters. |
| `certificate`, `certificate_work_scope`, `factor_witness`, `factor_expression`, `factor_query_status`, `etale_ring_multiplications` | Theorem resolver and explicit factor probe | Admitted theorem evidence and its work scope, finite factor evidence, probe disposition and product operations | Issuance and optional enrichment. A probe refusal or absence does not establish primality. Reused evidence carries original work rather than rewriting it as zero or measuring it again. |

## Source owners and observation packets

| Public observations or field group | Producer | Meaning and unit | Lifecycle and classification |
| --- | --- | --- | --- |
| Comma `safety.certificate` | RankFreeCommaTerm and registered release | Checked theorem binding, digest, proof scope, coverage and runtime lease status | Registration is a contract. Runtime verified is a live admission check. Reading registration alone does not open the asset. |
| Comma `temporal.clock`, `arithmetic.tropical` | Source-cycle writer and decimal-sector transfer | Cut and first-stop times in physical transitions, represented phase cycles, strict seam steps and queried value geometry | Demanded projections. Represented steps are distinct from writer computation. |
| Comma `execution_metrics.comma.index_read_bytes`, `index_block_read_bytes` | Indexed source-cycle store | Actual index and demanded export payload bytes read | Cumulative on the current query owner. Omitted before admission begins. |
| Comma `index_prefix_decodes`, `index_cycle_decodes`, `index_round_decodes`, `index_round_hits`, `index_shared_block_hits` | Prefix, routing cycle and semantic round stores | Successful decoding of each block kind, existing decoded round retrievals, and cross-owner authenticated raw-block hits | Cumulative on the observing owner. A shared raw hit can still cause a local decode. No count of untouched blocks is inferred from the writer horizon. |
| Comma `writer_completions`, `resolved_value_hits`, `operations`, `certificate_operations`, `operand_bits` | Indexed term and resource ledger | Completed writer demands, valid cached value retrievals, charged work, release-check charges and operand bit work | Cumulative on the observing owner. These counts use distinct units and track both cold and warm paths. The phase-cycle and phase-prefix fields separately record represented extent. |
| Reverse/add and `2rev10` `spatial.*`, `temporal.bank`, `temporal.open-ring`, `temporal.grammar`, `temporal.radix-walsh`, `temporal.birth-layers` | Directed bank, stencil, grammar and ordered carry owners | Source positions, phases, carry entry/exit maps, reflected residues and finite body geometry | Source-qualified observation. Scope booleans describe what the certificate can represent. Publication, application and reuse counters remain separate. |
| Reverse/add and reversals `arithmetic.modular`, `temporal.accumulator`, `temporal.closed-form`, `arithmetic.radix25-shift`, `temporal.carry-safety` | Family residue, held source, digit-field and correction owners | Moduli, residues, conditional transport and width information | Each view uses its stated modulus and source. An unavailable powered residue is not an endpoint value or a proof of an all-source law. |
| `physical_admission_steps`, `physical_admission_reversal_digits`, `physical_post_entry_steps`, `full_endpoint_materialized`, `raw_product_state_count`, `moore_minimal_state_count` | `temporal_mixed_adic_consumer` | Literal ticks and reversed digits to C0 entry, subsequent literal ticks, endpoint materialization and finite quotient cardinalities | Literal admission materializes the endpoint if the requested positive tick is the entry. Later ticks use symbolic power. Zero post-entry literal ticks is the path contract. The state counts describe the verified product and quotient. |
| Collatz `temporal.clock`, `temporal.macro`, `temporal.accumulator`, `temporal.innovation-borrow`, `temporal.diagonal-carry`, `temporal.carry-bellman` | Physical action, carry and cylinder observers | Requested physical ticks, accelerator event counts, ordered carry sides and finite relations | Per physical query. Witness lengths and executed actions are separate populations. |
| Collatz event `arithmetic.modular/twisted/hasse/hensel/tropical/factor`, `safety.execution` | Collatz event cylinder | Event prefix and associated residues, valuations, multipliers and safety | Event-domain results, which use their accelerated event coordinates and explicit physical duration where supplied. |
| Antihydra `temporal.clock/spacetime/diagonal-carry/macro`, `spatial.tape`, `safety.ledger`, `arithmetic.modular/twisted/hasse/hensel/mahler/tropical/factor` | Arithmetic source, literal model and finite Mahler observers | Total arithmetic returns after startup, conditional source data, physical moves and displacement, balances and finite safety | Source reports represent arithmetic coordinates. A bounded physical report uses the explicitly selected clock or tape. |
| `antihydra_factor_gcd_queries`, `antihydra_tape_projection_cells`, `antihydra_tape_hasse_terms`, `antihydra_directional_polynomial_samples` | Antihydra tape, divisor support and polynomial observers | Completed factor support evaluations, visited tape interval cells, Hasse terms and directional samples | Cumulative on the same query ledger. Repeated observations add their work. A tape interval shorter than its projection period charges only the cells visited. |
| `arithmetic.continued-fraction` | Ordered powers-of-five receiver and cylinder proof | Ordered coefficients, continuant and exact finite safety interval | Each digit window has an admitted source and a coefficient defined as digit plus one. Matrix and coefficient construction work use separate counters. |
| Prime `metrics` | Prime selection or inclusive-count owner | Ranked source result, query scheduler/factoring work, optional cache statistics | Snapshot before owner disposal. Prime-only fields appear on prime reports, with lease measurements only where supplied. |
| OEIS `source_work`, `execution_metrics_scope` | Same direct source owner used for the value | Observed row issuance and tile reuse for A000351, physical ticks and actions for A006577, count work for A000720 | Direct query ledger, or an unavailable scope when a boundary identity needs no owner. Aliases on ordinary native paths expose their existing metrics under the public OEIS coordinate. |
| `number-theory.root` and Fermat `ordered_carry_windows` | Étale-root and bounded Fermat carry owners | Root residues, signed boundary windows, source guards and conditional transports | Requested mathematics and bounded evidence. Neither publishes a primality result on its own. |
| `native_pair_tile_peak_bytes`, `native_pair_table_peak_bytes`, `native_pair_states`, `native_pair_births` | Native reverse/add receipt consumer | Maximum tile/table bytes across receipts, newly interned states and width births | Query-ledger work/peaks. The retired table-byte sum was a sum of per-call peaks. |
| Reverse/add `application_cache_*`, `table_cache_*`, `carry_*`, `paired_*` and behavior/audit categories | Powered reverse/add owner, ledger metrics and optional audits | Application lookup/reuse, carry work, ordered-pair work and retained audit categories | Read from the actual owners. Live audit values are distinct from the non-auditing execution snapshot. |

The [registered CLI capability catalog](cli.md#output-and-observations)
identifies the supported family/selector pairs. Work defined by the shared
ledger record and its domain-key registries keeps its existing per-counter
owner and unit. [Ledger metric records](../src/number_compiler/resources/metric_records.py) · [Temporal diagnostic records](../src/number_compiler/resources/temporal_diagnostic_records.py)

## Matrix and join packets

| Public field or field group | Producer / owner | Meaning and unit | Lifecycle and classification / disposition |
| --- | --- | --- | --- |
| `status`, `reason` | [Matrix observation publisher](../src/number_compiler/api/matrix_observation.py), family observers | Available or unavailable packet, with explicit refusal reason when supplied | Per demanded observation. Live status, no source action is authorized by the packet. |
| `matrix_kind`, `law`, `horizon.ticks`, `horizon.unit`, `coordinate.kind/value`, `source_index` | Matrix observation publisher, [Matrix registry contract](../src/number_compiler/api/matrix_contracts.py) | Selected registry contract, requested ticks and source coordinates | Per demand. Declared contract and request coordinates, not performed work. |
| `execution_authority` | Matrix observation publisher and ordered output | Detached packet cannot issue source actions | Per packet. Genuine invariant, false is a capability declaration. |
| `orientation`, `coefficient_ring`, `authority_scope` | Matrix observation publisher, ordered output | Product order, integer modulus, detached source-guarded scope | Per ordered packet. Mathematical contract. |
| `source_authority`, source index/residue/digit and endpoint residue, radix/position, offsets and physical/trace ticks | [Fermat powered port](../src/number_compiler/sequences/power_numbers/fermat_powered_port_matrix.py), [Mersenne trace port](../src/number_compiler/sequences/power_numbers/mersenne_trace_port_matrix.py) | Source-bound selected finite action and radix coordinates; tick units differ between Fermat and Mersenne | Issued summary. Exact witness and request geometry, not counters of runtime steps. |
| `conditional_rows`, `conditional_endpoint_residues` | Fermat and Mersenne powered matrix owners | Radix-sized conditional row domain and exact endpoints | Issued summary. Exact result and its finite cardinality, not executed child-join count. |
| `macro_registry`, `root_radial_*`, `modular_clock_periods`, `modular_clocks_successor_closed`, `conditional_ports_successor_closed` | Fermat and Mersenne source macro issuers | Admitted source/clock and conditional-port proof witnesses | Per issued source, contract and authenticated witness, not proof a matrix join executed. |
| `matrix_join_contract` | Fermat `FermatPoweredPortMatrix.packet` | Exact conditional-port composition law | Contract of the issued relation. |
| `matrix_report_version`, `summary_construction_mode`, `summary_composition_joins`, `summary_work_scope` | Fermat and Mersenne powered matrix issuers | Version 3. Direct issuance versus `.then` of issued children. 0 or 1 join performed when this summary was issued, excludes child issuance | Bound to sealed summary at issuance, remains its historical origin on reuse. A packet read itself performs no join. |
| `trace_status`, `selected_digit_path_status`, `trace` | Shared Matrix observation publisher and family packet owners | Chronological digits, carries and clock punctures, only when trace was explicitly requested | Conditional per view. `trace_status` distinguishes requested, not-requested and unavailable, including simultaneous matrix/trace demands. Trace has separately bounded physical or trace ticks. |
| `primality_authority`, `complete_signed_fold_certified`, `complete_cyclic_fold_certified` | Fermat and Mersenne matrix owners | Scope of finite source observations relative to candidate-primality proof | True invariant about packet scope, not a measurement. |
| `width_bits`, `modulus`, `canonical_source_wrap_bits`, `canonical_source_wrap`, `canonical_inlet_low`, `canonical_inlet_high_correction` | [Fermat signed boundary](../src/number_compiler/sequences/power_numbers/fermat_negacyclic_halo.py) | Exact finite negacyclic source and inlet coordinates | Issued result and certified quantities. |
| `composition_joins`, `equal_span_joins`, `temporal_matrix_join_mode`, `join_counts_scope` | [Mahler center packet](../src/number_compiler/sequences/antihydra/mahler_center_packet.py), [Mahler fiber join](../src/number_compiler/sequences/antihydra/mahler_center_fiber_join.py) | Source-certified whole-summary joins and equal-span joins represented in the issued transfer | Issuer-bound composition provenance, distinct from sparse Boolean relation work. A direct 16-tick issue has zero certified block joins. |
| `conditional_relation_work.*` | [Mahler sparse relation](../src/number_compiler/sequences/antihydra/mahler_center_sparse_relation.py), [Mahler relation work](../src/number_compiler/sequences/antihydra/mahler_center_relation_work.py) | Candidate transitions, sparse emitted/visited/composed edges, sparse row joins, sparse compositions, row materializations | Producer-owned summary-construction counters. Direct 16 ticks execute 15 sparse compositions. Packet labels scope and sparse-only mode. |
| `mahler_center_matrix_physical_steps`, `candidate_transitions`, `sparse_edge_visits`, `sparse_products`, `row_materializations` | Mahler relation work work sink and [Mahler matrix publisher](../src/number_compiler/api/mahler_matrix_observation.py) | Actual pointed steps, transition and edge visits, sparse products and row materializations | Incremented at execution sites on the query ledger. Zero is available only after the corresponding observer initializes its counters. |
| `source_certified_physical_ticks`, `source_fiber_edges_certified`, `source_witness_pruned_relation_entries`, `actual_pointed_path_*`, `source_prefix_ledger_safe` | Mahler center packet, source witness | Finite certified source span, source-fiber cardinality, pruned relation entries and source safety | Certificate quantities. Ledger safety is null when initial balance was not supplied. |
| `temporal_repeat_certified`, `indefinite_carry_driver_certified`, `physical_continuation_authorized` | Mahler packet and observer | Finite-source scope, no asserted indefinite repeat or physical continuation | Invariants attached to the finite packet. |
| `work.rows`, `work.digits`, `work.digit_folds`, `work.matrix_joins` | `mahler_cf_temporal_band.temporal_band` | Opened source rows, opened ordered digits, performed coefficient folds, performed full 2×2 matrix products | Per request; explicit work schema version 3. Refusal and identity have measured zero after no rows or products. On 19 rows/cut 4/width 2/mod 25, values are 4, 8, 8 and 4. Prior schema mixed folds and products in `matrix_joins`. |
| `mahler_cf_temporal_opened_rows`, `opened_digits`, `digit_folds`, `matrix_joins`, `identity_hits`, `inverse_suffixes` | temporal CF owner and its query ledger | Measured actions in their stated units | Ledger-lifetime cumulative counters, as distinct from the per-request packet. |
| `source_generation`, `physical_interval`, `physical_ticks`, `pair_depth`, `source_pair`, `source_width`, `target_width`, `conditional_endpoint_pairs`, `transition_rows`, `affine_transition_rows` | [Reverse/add source transfer](../src/number_compiler/sequences/reverse_add/admission/source_transfer.py) | Source-bound finite Q19 pair relation and width data | Per requested packet. Exact inputs and overapproximated relation with `matrix_semantics` explicitly labeled. |
| `source_root_assignment_joined`, `source_pair_path_guarded`, `exact_completed_children_joined`, `future_q19_roots_constructed` | Reverse/add source transfer | Scope of projected summary versus requested exact trace | Summary and trace have different true/false values. These describe what the packet proves or issued, not general family capability. |
| `source_guard_applied_before_matrix_composition`, `physical_repeat_certified`, `future_repetition_claimed` | reverse/add and 2rev10 source-transfer owners | Admission ordering and bounded future scope | Per path. True/false capability and guard facts, not operation counters. |
| `source_root_local_diagnostic`, `target_root_local_diagnostic` | reverse/add and 2rev10 source-transfer owners | Local source arena node IDs | Diagnostic identifiers scoped to the owner, not semantic action identity. |
| `actual_projection_work.*` | [Double-reversal predictive border](../src/number_compiler/sequences/double_reverse/temporal_predictive_border.py) | Before/after ledger deltas for HashLife cone builds/hits, ring requests, source/operand/stencil cells, packed work, guards and fallbacks | Work for that endpoint projection; retain producer-defined units and logical-work labels. |
| `target_border_projection_modes.left/right`, `pointed_target_border` | 2rev10 predictive packet | The executed forced, packed-ring or budget-fallback path on each side and its exact target edge | Matrix report version 3. One exact target border with side-specific provenance. |
| `source`, `endpoint`, `physical_ticks`, `normalized_steps`, `odd_events`, `units_carry_transfer`, `forced_tens_carries` | Collatz `named_border_carry_matrix.powered_from_term` via Matrix observation publisher | Issued source and endpoint, distinct physical and normalized clocks, odd events and conditional units carries | Per admitted request. Unavailable branch has reason and does not invent counts. |
| `source_guard_admitted`, `physical_repeat_certified` | Collatz matrix observer | The successful branch obtained an admitted source, and the finite packet asserts no physical repeat | Capability/witness facts for packet, not executed join counters. |
| `source_index`, `steps`, `start_phase`, `terminal_phase`, `initial_port`, `terminal_port`, `source_coverage`, `phase_coordinate` | 5rev10 `FiveSourceTransfer` | Exact finite port endpoints, physical ticks, mod-45 phase and issued source coverage | Per demanded matrix. With the shared trace status, an empty optional trace is explicitly distinguished from a requested trace. |
| `source_index`, `physical_ticks`, `start_phase`, `terminal_phase`, `phase_coordinate`, `channels`, `source_coverage` | `arithmetic/contracts/ordered_output.OrderedBandOutput`, family owners | Source coordinate, clocks, channel order and exact finite coverage | Per issued ordered observation. Null phase means no declared phase clock. |
| `matrix_multiplications`, `source_letters_read` | ordered output family producers | Ordered matrix multiplication calls and source-letter reads | Per issued output, distinct work units. |
| `matrix`, `matrices`, `covectors`, `trace` | Ordered output and temporal CF owners | Mathematical result; optional chronological rows | Per requested projection. Empty trace must be interpreted with the request, not as a zero work counter. |

## Family owner counters

| Public or ledger field | Owner and definition | Unit and lifecycle | Classification and disposition |
| --- | --- | --- | --- |
| `collatz_first_hit_physical_ticks` | [Collatz first-hit owner](../src/number_compiler/sequences/collatz/execution/first_hit.py), physical duration of admitted segments, terminal action, odd steps and halvings | Physical ticks completed in one invocation, including before refusal | Live source work/output clock. Zero at seed 1. New injected bounded ledger exposes it to A006577. |
| `collatz_first_hit_{terminal,halving,segment,odd}_actions` | Same owner, increment at each actual branch consumed | Calls to each distinct action within the owner | Live work, absent when no such action was used. A represented multi-tick segment is one action. |
| `mahler_cf_direct_row_issuances` | [Powers-of-five digit receiver](../src/number_compiler/sequences/antihydra/mahler_pow5_digit_receiver.py), newly issued direct source row | Rows per ledger lifetime | Live work. A000351 helper now exposes this ledger without performing another query. |
| `mahler_cf_direct_row_tile_hits` | Same owner, authenticated same-owner whole-row tile lookup | Hits per ledger lifetime | Live reuse. A separately constructed CLI owner need not hit. |
| `mahler_cf_direct_row_source_reads` | Same owner, reading an admitted tile's quotient to construct its unretained digit string | Reads per ledger lifetime | Live source work, distinct from a retained-digit hit. |
| `prime_balanced_native_work` | [Prime balanced count](../src/number_compiler/sequences/prime/balanced_count.py), native `spent` reply, charged even on refusal | Native budget work units over one selector context | Live charged work. This unit is defined by the native count budget, not CPU time or prime counts. |
| `prime_scheduler_work`, `prime_scheduler_peak_entries`, `prime_native_work`, `prime_native_peak_rows` | Successor scheduler and native count owner | Successor scheduler operations and live entries, native budget units and live profile rows | Per selection. The two owners no longer contribute to each other's totals or peaks. Values without the corresponding owner are null. |
| `prime_balanced_peak_rows`, `prime_balanced_peak_basis_primes` | [Prime selection](../src/number_compiler/sequences/prime/select.py), maximum over one native count owner | Rows, basis primes per selector context | Measured high-water values. One ledger publication per selector context. |
| `prime_balanced_retained_profile_rows`, `prime_balanced_retained_terminal_rows` | Same, remaining rows at snapshot | Rows at selector snapshot | Measured retention, distinct categories. |
| `shared_cache_entries`, `shared_cache_bytes` for prime | `PrimePrefixRank.shared_metrics` | Process-cache lease snapshot entries and bytes, not query-allocated memory | Unavailable without a lease. The producer now returns None rather than invented zero. Request-local cache hit/miss counts remain zero when no lookup occurred. |
| `five_reverse_portable_attempted_ticks` | [Five-reversal term](../src/number_compiler/sequences/five_reverse/term.py) | Portable scalar or packed physical ticks attempted, including refusal | Live portable work. Replaces the mixed `five_reverse_exact_steps` field. |
| `five_reverse_native_represented_ticks` | Same, native diagonal completion | Physical ticks represented by completed native actions | Source-clock extent, distinct from actual native tile and gate work. |
| `five_reverse_digit_reads` | Same, `_next` scalar path | Completed decimal digits read by scalar fallback | Live work only on scalar path. It excludes packed or native digits. |
| `five_reverse_packed_executed_pairs` | Same owner, `PackedFiveWork.executed_pairs` | Executed portable packed two-tick pair operations | Live work. For the 128-tick portable example it is 64; it is unavailable on native routes. |
| `five_reverse_packed_logical_digit_reads` | Same owner, `PackedFiveWork.digit_reads` | Represented decimal digit reads by portable packed executor | Live represented extent, not CPU memory reads or physical row builds. For the cited 128-tick path it is 2,412. |
| `native_diagonal_tiles`, `native_diagonal_fringe_gates`, `native_dense_word_updates` | [Native reversal adapter](../src/number_compiler/arithmetic/carry/native_reverse_actions.py) after checked native reply | Native tile evaluations, fringe gates, word updates respectively | Live work, conditional on that native path. Owner-ledger values now surface in `construction.native_reverse_work` without triggering native execution. |
| `native_diagonal_table_entries`, `native_diagonal_table_bytes` | Same, per accepted native diagonal reply | Sums of reply table entries and payload bytes over successful calls | Cumulative allocation-related quantities, not current retained table state or a peak. |
| `native_pair_bands`, `native_pair_joins`, `native_pair_pulls` | Same, native pair work receipt | Bands, joins and pulls per successful call | Live work. Report separately, no conversion to physical ticks. |
| `reverse_quotient_q19_edge_{source_reads,native_calls,cells,reused_ticks}` | [Q19 edge checkpoint](../src/number_compiler/sequences/reverse_add/admission/q19_edge_checkpoint.py) | Source digits, native calls, evaluated cells, represented reused ticks respectively | Live on admitted Q19 edge requests. Reused ticks count transported extent, never elapsed execution work. |
| `double_reverse_c0_point_acquisitions`, `double_reverse_c0_point_cache_hits` | [Double-reversal pointed aperture](../src/number_compiler/sequences/double_reverse/c0_pointed_aperture.py) | Attempts, authenticated point hits | Live work/reuse. Query owner and demand guards remain distinct. |
| `double_reverse_c0_packed_physical_span`, `double_reverse_c0_packed_full_prefix` | Same, successful packed source receipt | Physical ticks represented and literal full prefix ticks | Source clock metadata over successful receipt. Physical span is not quartet-call count. |
| `double_reverse_c0_packed_{quartets,quiet_pairs,cell_evaluations}` | [Double-reversal packed aperture](../src/number_compiler/sequences/double_reverse/packed_c0_aperture.py) | Completed quartet sweeps, quiet pair sweeps, evaluated mask cells | Live work on success and refusal. An exception inside a sweep cannot report partial sweep cells because the primitive returns its aggregate only on completion. |
| `double_reverse_c0_packed_peak_live_bits` | Same, packed frontier and temporary data envelope | Peak bits across issuer calls | Replaces misleading cumulative `packed_live_bits`. This is a bounded payload estimate, distinct from Python object overhead and ledger node peaks. |
| `double_reverse_c0_suffix_return_{edges,pairs,cells}`, `suffix_transported_ticks` | Pointed aperture miter and consuming lookup | Checked graph edges, pair transfers, evaluated cells, represented reused ticks | Live miter work and represented extent. Transported ticks are not executed work. |

Native refusal before an accepted receipt can leave internal work unavailable.
The reporting path retains already published measurements and does not rerun
native, physical or certificate work to fill an absent field.

## Compatibility

Schema 9 is the current CLI metrics and Python ledger format. `schema_version`
versions the top-level metrics object and its execution snapshot.
`metrics_schema_version` identifies that revision in the Python ledger record.
The ordinary response envelope keeps its query coordinates and result format.

- Read descriptor work from the matching family record. The descriptor
  `raw_squarings` and `raw_squarings_scope` fields are gone. Use the measured
  certificate acquisition and specialization fields from the version-3
  certificate.
- Read family actions by `family_work[].counter_prefix`. The flat `action`
  copy and the duplicate reporting-snapshot fields are gone. Read Comma
  work from the indexed owner under `execution_metrics.comma`.
- The external names of supported reverse/add queries remain the same.
  Read cache and action measurements by their canonical Python attributes.
  Permanently unwritten spacetime fields and the historical `hashlife_*`
  attribute aliases are gone. Powered Collatz and reverse/add use
  `UnindexedMetrics` and omit indexed-tile measurements. The indexed
  collector keeps the fields measured by its own scheduler.
- Use version-3 matrix packets for source witness scope and issuer work.
  Mahler sparse relation work, certified block joins and CF coefficient
  folds/products use their own units. The former unwritten Mahler dense
  product field is gone. The 2rev10 predictive packet has one exact target
  border and identifies how each side was obtained.
- Use `work_schema_version` 3 to read the CF temporal band work object and
  `certificate_report_version` 3 for the changed special and Comma evidence
  packets. The outer special-number observation has `theorem_report_version`
  3 and exposes ring products only for a performed factor probe. Proof metadata is a contract. A certificate work count belongs
  to the issuance that recorded it.
- Inactive wire lanes are absent. An active measurement can explicitly
  report that it is unavailable. A measured zero remains zero.

Repository callers and maintained integration checks now consume the
current fields. No concrete consumer of a default legacy serializer was
found in this audit. [Metrics reference](metrics.md)

## Audit coverage

The inventory groups the active reporting surfaces by producer. The dated
validation record tracks the static and live checks. Dynamic counter names
require producer and consumer tracing before retirement.
[Dated reporting validation](sprints/week-of-2026-11-29/release-validation.md#november-30-metrics-schema-9)

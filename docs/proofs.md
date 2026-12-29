# Proof index and acceptance

[Reversal sessions](#reversal-session-scope) · [Antihydra ledger](#mahler-safety-and-the-antihydra-ledger) · [Dyadic readouts](#dyadic-reversal-readouts) · [Octal XOR](#octal-xor-source-laws) · [Comma](#comma-arithmetic-and-source-cycle-release)

The Isabelle sources are registered in
[`proofs/isabelle/ROOTS`](../proofs/isabelle/ROOTS) and its registered owner `ROOT` files. Registration
is the acceptance boundary: a theory file is not considered checked merely
because it exists in the tree or is imported by an editor session.

Run all builds through `python -m devtools.checks.release --suite proofs`,
optionally selecting registered sessions with `--session SESSION`. The default
and the aggregate release select all registered proof roots except the optional
Comma `audit/` and `bounded_decade/` roots. Dependencies of required proofs
remain required regardless of directory. Run an optional audit by selecting its
session explicitly, for example `--session Comma_Selected_Return_Blocks`.
Each session has a native 300-second timeout, with four prover threads and one
session building at a time under an aggregate 6-GiB process-tree guard; see [the validation policy](development.md#reproducible-release-commands).
Dated build results and historical validation limits are recorded in the
[sprint records](index.md#sprint-history-and-provenance).

## Counting supported inputs and finding the first failure

[Functional support contraction](../proofs/isabelle/shared/arithmetic/carry_dynamics/Functional_Support_Contraction.thy)
is part of [Shared Carry Dynamics](../proofs/isabelle/shared/ROOT).
The guard can be checked on a source before extension. Counting its
accepted images preserves the count when the extension is injective.
The theory also proves the unit-chart carry bound, the disjoint split of
a sum by its first bit, and the first-hit laws for an ordered pair of
blocks. A hit in the first block is final. Otherwise the next block takes
the outgoing state and adds the length of the first block to its hit index.
These are algebraic lemmas. The native lookup tables, mask compiler and
Python dispatch are checked separately by differential tests.

### Ordered power-of-five tiles

[Power-of-five parent tiles](../proofs/isabelle/shared/arithmetic/pow5_parent_tiles/Pow5_Parent_Tiles.thy)
proves the two carry ports and the equation for adjoining a higher prefix.
The ordered product lemma shows why each successive higher block acts
on the left. [The shared session registration](../proofs/isabelle/shared/ROOT)
checks these laws independently of Python and C++ execution. They do
not justify skipping successive powers.

[Pow5 source arithmetic](../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_CF_Pow5_Source.thy)
relates the padded decimal suffix to a binary residue, bounds the ordered
carry-pair index and proves the additive split under a vanishing cross term.
The progression and inverse-index lemmas require a square-zero increment
and a valid inverse in their respective rings. Native sorting, Euclidean
floor sums and dispatch rely on differential tests.

## Spatial content identity

Two arenas can recognize the same tile even when each assigned it a different
local handle. The identity follows the ordered tree under the same family and
alphabet. The digest selects candidates, then exact tree comparison confirms
the match. Handles and cached responses still belong to their issuing arena.

`Spatial_Tile_Identity` proves exact structural key equality and the
recovery and composition laws for directed reversal views. The shared Python
identity preserves child order. A family that folds orientations needs its
own directed response theorem. [Spatial identity theory](../proofs/isabelle/shared/spatial/tile_identity/Spatial_Tile_Identity.thy)

## Reversal session scope

A moving decimal position can repeat even when the same rule gives the
wrong digit at tenths. For `1/7` the first pair gives 5 at tenths and
the repeating bulk would give 7. The [seventh theory](../proofs/isabelle/families/double_reverse/fractional/Double_Reverse_Seventh.thy)
checks the six-digit source identity, the two-pass stencil, the 13-row
recurrence and the 78-pair moving read with its shorter-period witnesses.
The cone theorem assumes the source digits and the interior transition.

The [exact seed theory](../proofs/isabelle/families/double_reverse/fractional/Double_Reverse_Exact_Seeds.thy)
checks carry arithmetic, root bounds and fixed decimal scales. The
[alignment tests](../tests/api/test_fractional_certificate_alignment.py)
compare the rational evaluator with all 1,000 three-digit neighborhoods
and two moving cycles. The [square-root tests](../tests/api/test_sqrt_double_reverse.py)
check a 17-digit read after two ticks.

For an irrational input such as √2, at least one of the first four
threshold masks never settles into a repeating pattern. Each mask records
whether a decimal digit of the input scaled by 1, 2, 4 or 8 is at least 5.
The [open-tail theory](../proofs/isabelle/families/double_reverse/fractional/Double_Reverse_Open_Tail.thy)
recovers the source digits from adjacent joint masks. It also proves
`five_mask_binary_equivalence`. For any property false at zero, asking
whether every irrational input has a normalized mask with that property
among the first five is equivalent to asking whether every irrational in
[0, 1) with only decimal digits 0 and 1 has it. The fifth mask uses scale 16.
The equivalence leaves the transcendence conjecture open.

The [Seed 37 cover theorem](../proofs/isabelle/families/double_reverse/seed37_five_cover/Double_Reverse_Seed37_Five_Cover.thy)
tracks a 21-digit window using 17 overlapping groups of five digits.
Given a covered input and the phase and boundary digit, the next cover
contains the successor for either exterior carry. The [physical entry](../proofs/isabelle/families/double_reverse/seed37_physical_cover_entry/Double_Reverse_Seed37_Physical_Cover_Entry.thy)
binds this cover to the actual reflected digits at positions 188 through 208
at tick 3,181. They read `957178453121627004889`. Proving a permanent
return still requires a continuing boundary driver and a closed sequence
of covers.

For bounded development checks, the [rail source verifier](../devtools/verification/rail_cycle_source_verify.py)
replays the literal seed independently, checks the coupled prefix and cover
through two finite passes, and binds the compact RUP formula to the resulting
words before checking it. It supports the listed shallow Seed 12, 37, 97,
and 196 fixtures, with a 5,000-tick and 3,000-digit replay limit. The checker
confirms that its finite source reconstruction matches the certificate; the
hash itself does not prove that reconstruction correct. This executable
check is not an Isabelle theorem or an all-future physical-width proof.

### Checking finite relations for the four √2 masks

The [integer checker](../devtools/verification/check_2rev10_height.py)
tests whether a nonzero integer combination of 1, √2 and one carry mask
can vanish when every coefficient has magnitude at most 10^332.
It checks four tracked witnesses in `2rev10-height.json`
using 999 fractional digits. Here the first mask bit has weight 1/100.
Run `python -m devtools.verification.check_2rev10_height` from the checkout.

The [height bound](../proofs/isabelle/families/double_reverse/height_split/Double_Reverse_Height_Bound.thy)
proves that a relation would give a vector with squared length below
7 times the squared height, contradicting the checked Gram inequalities.
The [determinant identity](../proofs/isabelle/families/double_reverse/height_split/Double_Reverse_Height_Determinant.thy)
bounds the third minor using the scale and a unimodular basis change.
These are general HOL implications. The Python run checks the concrete
inputs separately and gives no conclusion at larger heights.

### What a finite check establishes

For `10^-662`, tenths at an even tick reads the 662nd digit from the
units end of the seed-1 integer orbit. The [seven witnesses](../tests/validation/reversal/test_seed1_cut662_witnesses.py)
include a mismatch at tick 16,444 and a match at 16,446 after a shift of
1,728 ticks. The theorem `even_cut_662` transfers an assumed integer
return to this readout. The witnesses leave that all-future premise open.

For seed 1 at cut 109, the [selector test](../tests/validation/reversal/test_seed1_cut109_selector.py)
holds the left boundary fixed and lets the right carry vary. A path can
return to the same sheet at width 13. At width 14 the selector must
switch sheets. This checks behavior that a single orbit misses. Proving
that the seed enters the guard and stays there remains a separate
obligation. No packaged lookup relies on this test.

For seed 196 at cut 5,631, run the [development replay](../devtools/verification/check_seed196_cut5631.py)
with `python -m devtools.verification.check_seed196_cut5631` and a C++20
compiler for the [literal orbit](../devtools/verification/seed196_cut5631.cpp). The replay starts at the seed and reaches tick 180,000. It
checks 576 four-tick blocks on the rail that reads from the units end
on even ticks and the leading end on odd ticks. The Isabelle lemma
`aligned_rail_196` assumes the block return. A kernel proof of entry
and closure is still needed for a certified runtime read.

### Adjacent cuts for seeds 196 and 89

Read seed 196 from the leading end on even ticks and the units end on
odd ticks. Cut 151 repeats after 384 ticks from tick 3,005. The next
digit needs two turns of that driver. Cut 152 has least period 768
from tick 3,016, and that return fails one tick earlier.

The overlap checker follows both edges until their sets fit inside the
starting sets with the same orientation. It checks each distinct edge
transition and requires one readout for every admitted row. Cut 152
uses the resulting driver and a four-step action over sets of windows
with either exterior carry. Returning the whole literal window is
unnecessary. The [seed 89 transfer](../proofs/isabelle/families/double_reverse/seed89_transfer/Double_Reverse_Seed89_Transfer.thy)
uses the fact that reversing 89 and doubling gives 196. Switch the
reading ends and add one tick to each start. These single-digit results
give no additional runtime lookup or guarantee at cut 5,631.

### Reproducing proofs from a clone

Use the tracked theories, test sources and declared toolchain. Proof
checks must run without downloaded archives, local research files or
previous exports. This applies even to archives with pinned hashes.
Build temporary outputs from the checked-out sources. Ordinary wheel
building and inspection remain part of distribution verification.

The [`Double_Reverse_Temporal_Core`](../proofs/isabelle/families/double_reverse/ROOT) session owns the shared decimal arithmetic and reflected physical stencil. Narrow guard and fractional consumers can reuse that session without rebuilding the SLP and endpoint theories.

The [`Double_Reverse_Temporal_Refinement`](../proofs/isabelle/families/double_reverse/ROOT) session checks reflected SLP seams,
normalization, block construction, emission and endpoints. Its endpoint theory
derives odd and even physical values for `2rev10` and `5rev10` from admitted
decimal inputs. [Endpoint theory](../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Reflected_SLP_Endpoint.thy)

Two different admitted `2rev10` borders can share a phase and then gain the
same number of digits at every step of a finite run. This holds even when
their inward carries differ. The quotient preserves width growth on the
closed border. Reading the digits themselves still requires the source.

[`Double_Reverse_Selected_Width_Check`](../proofs/isabelle/families/double_reverse/ROOT) proves the one-step match and lifts
it to equal-length lists of admitted carries in
`double_reverse_width_growth_bisimulation_trace`. It gives two distinct
borders with the same phase and checks ordered width-response composition.
[Selected width theorems](../proofs/isabelle/families/double_reverse/selected_width/Double_Reverse_Selected_Width.thy)

Two neighboring output digits of a reversed doubling recover one input
digit and the carries on either side. The
[ordered reflection proof](../proofs/isabelle/families/double_reverse/selected_width/Double_Reverse_Reflected_Marker_Lift.thy)
derives this after high-zero trimming in
`double_reverse_physical_reflection_seams`. Repeating a marker still needs
a closed source relation that supplies those neighbors at each return.
The [cut-415 control](sprints/week-of-2026-12-13/native-actions.md#december-14-signed-cut-control)
shows why checking only the current carries is insufficient.

Two decimal digits can sum to 18, but adding them passes just one bit
to the next column. The [Q19 packed scan](../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_Q19_Packed_Lanes.thy)
therefore takes a Boolean carry and a list of
[bounded sums](../proofs/isabelle/shared/arithmetic/carry_dynamics/Shared_Carry_Tape.thy).
Doubling also passes a single bit. Its [overlap guard](../proofs/isabelle/families/double_reverse/cut_guards/Double_Reverse_Overlap_Guard.thy)
uses the [shared decimal balance law](../proofs/isabelle/shared/arithmetic/carry_dynamics/Shared_Carry_Domain.thy)
to compute that bit. Multiplication by five passes a value from zero
through four. The [packed consumer](../proofs/isabelle/families/five_reverse/five_reverse/Five_Reverse_Packed_Consumer.thy)
proves the conversion once for the word and sheet proofs. The raw
conversion laws require valid input bounds.

The [`Five_Reverse`](../proofs/isabelle/families/five_reverse/ROOT) session includes packed-word and budget consumers for the
two-step action, BCD validity, width bounds and first refusal. The executable
lexicographic prefix comparison has differential coverage. A direct refinement
of that implementation remains open. [Dated integration evidence](sprints/week-of-2026-11-15/november-20-performance-ports.md)

The [`Five_Reverse_Selected_Pair_Check`](../proofs/isabelle/families/five_reverse/ROOT) session checks which low two digits
the first physical step produces from the source's leading pair. The theorem
`five_reversed_source_low_pair` gives the exact remainder modulo 100, and the
seam lemmas distinguish zero trimming from a nonzero units digit. The full
physical width and trim bridge is covered by literal controls and remains
open in Isabelle.
[Selected pair theory](../proofs/isabelle/families/five_reverse/selected_pair/Five_Reverse_Selected_Pair.thy)

For a five-reversal prefix, the next two steps can shorten the number.
`FiveReverseTerm.source_prefix_after_two(k)` checks the original seed and
returns the possible prefixes in incoming carry order from 0 through 4.
Only a unanimous menu supplies an exact prefix. A refusal leaves the ordinary
evaluation path unchanged.

The [conditional prefix guard](../proofs/isabelle/families/five_reverse/prefix_guard/Five_Reverse_Prefix_Guard.thy)
in `Five_Reverse_Prefix_Guard_Check` checks the multiplication split, two-step
width summary, two shrinking examples and alternation given closed phase sets.
The 170-prefix graph from 258 is an executable regression. The proof does
not establish that every physical step stays inside the graph.

The [`Five_Reverse_Uniform_Band_Check`](../proofs/isabelle/families/five_reverse/ROOT) session checks a separate full-endpoint
action. It proves the exact receiving word for a uniform interior after
the incoming carry, shows the receiving digit stays nonzero, and checks
that physical high-zero trim then affects only the unresolved fringe.
[Uniform band theory](../proofs/isabelle/families/five_reverse/uniform_band/Five_Reverse_Uniform_Band.thy)

Within `Double_Reverse_Temporal_Refinement`,
[`Double_Reverse_Point_Receiving`](../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Point_Receiving.thy)
checks the physical collared suffix step and earliest feasible C0 anchor
within a width residue class. `rev10_equal_receiving_responses` licenses
eliding the fifth-cell selector for an equal digit response. Continuation
requires a separately authenticated outgoing seam.

## Canonical spatial and finite-clock lemmas

[`Reverse_Boundary_Germ_Local`](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Boundary_Germ_Local.thy)
in `Reverse_Residuals` checks the finite Q95 boundary encoding, blank rejection,
threshold carry, equality wire, reflected edge ordering and symbol-complement
carry conjugacy. Its successor-factor theorem requires agreement on every
admitted pair of occurrences; finite doubled-clock agreement is insufficient.
The explicit pair-field counterexample concerns a bare three-cell observation,
not an occurrence-parameterized temporal transformer. See the
[candidate audit](research/reverse-add.md#three-cell-temporal-boundary-candidate)
for the separate seed-196 clock/germ experiment.

[`Mirror_Pair_Step`](../proofs/isabelle/families/reverse_add/reverse_residuals/Mirror_Pair_Step.thy) owns
`palindrome_nth_reflect`; both publisher and growth branches import it. Its
assumptions are palindrome admission and an in-range index. It is a spatial
lemma, not temporal constructor refinement.

[`Runtime_Cylinder_Refinement`](../proofs/isabelle/integration/etale/etale/Runtime_Cylinder_Refinement.thy)
proves finite semantic observer equations and bounded counterexamples.
`reassociation_preserves_clock_transfer` and
`event_clock_s_arithmetic_exponents` concern its event-word model; they do not
bind the production source or supply terminal primality evidence.

[`Fermat_Four_Signed_Rotation`](../proofs/isabelle/integration/etale/etale/Fermat_Four_Signed_Rotation.thy)
in [`Etale_Primary_Carry`](../proofs/isabelle/integration/etale/ROOT) checks the F4 source anchor, signed phase and Pépin
terminal. The session exports the checked source and phase values. The
release runner compares the native export with the packaged receipt, and
the installed gate checks the signed specialization and its work counters.

The [Fermat tripling root theory](../proofs/isabelle/integration/etale/tripling_roots/Fermat_Tripling_Roots.thy)
checks the exact base-three starting residue at each admitted matrix index.
The release gate compares the checked export with the wheel resource. The
bounded matrix query then powers ordinary tripling and reports the canonical
endpoint and requested low wrap quotient. The root receipt concerns the
matrix source, and the primality receipts have separate owners.

[`Fermat_Joint_Character`](../proofs/isabelle/integration/etale/joint_character/Fermat_Joint_Character.thy)
checks the F4 joint anchor and the F5 and F6 projected root identities.
The compositeness proof raises the identity to kill the signed rotation
and applies the quadratic character of 5 under the prime hypothesis.

[`Mersenne_Eleven_Character`](../proofs/isabelle/integration/etale/mersenne_character/Mersenne_Eleven_Character.thy)
constructs the quadratic ring modulo 2047 and proves the conditional
Frobenius and norm laws. Its projected-root identity contradicts the
prime hypothesis. The same theory checks the local binary carry equations
used by the supplied-fold API.

[`Mersenne_Thirteen_Progression`](../proofs/isabelle/integration/etale/etale/Mersenne_Thirteen_Progression.thy)
proves that every potential prime divisor below the square-root bound lies
in three explicit slots and checks those slots against 8191.

The common forward-carry append law is owned by
[`Reverse_Residuals`](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Residuals.thy), beside `carry_out`.
Publisher and two-port proofs reuse it; the harmonic port folds reuse HOL's
`fold_append`. Comma's scale-100 borrow equations remain separate because they
express a different recurrence.

[`Comma_Sector_Rows_Core`](../proofs/isabelle/families/comma/audit/comma_decade_masks/Comma_Sector_Rows_Core.thy)
owns row coverage, restriction, joins and nonzero filtering. The generic
[`response projection`](../proofs/isabelle/families/comma/audit/comma_response_base/Comma_Response_Rows.thy)
proves that filtering zero masks preserves the complete response. These are
standalone audit proofs of a historical root-publication interface. The current
production authority is the checked source-cycle release.

## Finite saturated threshold actions

[`Associated_Action_Core`](../proofs/isabelle/integration/associated_actions/ROOT) now depends directly on HOL. Its scalar algebra never
needed the decimal temporal constructor. The optional
[`Source_Chart_Selector_Fusion`](../proofs/isabelle/integration/decimal_reverse_add/integration_decimal/Source_Chart_Selector_Fusion.thy) theory remains registered in
[`Decimal_196_Integration`](../proofs/isabelle/integration/decimal_reverse_add/ROOT), with its original temporal dependencies. No theorem
or aggregate acceptance target was removed.

The new
[Collatz_Saturated_Threshold_Composition](../proofs/isabelle/integration/associated_actions/integration/Collatz_Saturated_Threshold_Composition.thy)
connects the shared skew endpoint and finite inverse-threshold envelope:

- `saturated_endpoint_then` and `saturated_safety_then` state chronological
  endpoint composition and contravariant threshold pullback, including the
  empty envelope.
- `saturated_finite_descent` equates a finite union of strict line comparisons
  with comparison against the envelope. Interpreting those lines as trajectory
  descent additionally requires their source-prefix inverse-map construction;
  equality is not strict descent.
- `equal_slope_elimination` and `middle_line_dominated` justify the two
  deletion rules used by the rational upper-hull normalizer.
- `high_fiber_deck_25` reduces a supplied six-event high-fiber multiplier
  729 modulo 64. Source selection remains a separate prerequisite.

These are finite algebra and rewrite lemmas. Full Python hull-stack refinement,
canonicality, source-selector refinement and a bound on source application are
not implied. Oracle audits cover the exported results in the registered
`Associated_Action_Core` and [`Antihydra_Mahler_Integration`](../proofs/isabelle/integration/antihydra_mahler/ROOT) sessions.

## Inventory and existing branches

[`Collatz_Cylinder_Refinement`](../proofs/isabelle/families/collatz/ROOT) checks
`collatz_physical_admitted_leaf_loop_refinement` and
`collatz_physical_d4_base_refinement` in
[Collatz_Physical_Cylinder_Lift](../proofs/isabelle/families/collatz/temporal_collatz/Collatz_Physical_Cylinder_Lift.thy).
The model matches the shared residue owner's bounded generator updates for
the physical Collatz law: current value, affine numerator/denominator, branch
labels, odd count, delta and minimum. Existing dyadic lift/split theorems justify
the transported right source. This does not prove the complete Python worklist,
resource accounting or a sublinear cold constructor; see the
[D4 sprint record](sprints/week-of-2026-09-20/shared.md#bounded-d4-bases-and-larger-transported-powers).

The [Collatz cylinder constructor](../proofs/isabelle/families/collatz/temporal_collatz/Collatz_Cylinder_Constructor.thy)
also proves `physical_collatz_distinct_time_actions`. For `n < m`, input
`2^m` distinguishes the whole time actions at `n` and `m`. This explains
why a complete source-independent action retains its exact duration even
when a source-bound cycle or high-fiber refinement compresses execution.

The [`Reverse_Digit_Terminal`](../proofs/isabelle/families/reverse_add/ROOT) session also checks
`streamed_digits_refines_terminal` in
[Reverse_Digit_Terminal_Refinement](../proofs/isabelle/families/reverse_add/reverse_terminal/Reverse_Digit_Terminal_Refinement.thy).
It proves the single-carry streaming fold used by the D1/D2 output iterators
equals the existing digit normalizer for admitted pair coefficients below 19.
It does not construct those coefficients or prove arbitrary temporal closure.
The [weekly validation record](sprints/week-of-2026-09-20/shared.md#temporal-production-agent-wave)
records the registered build and its scope.

Run the fast structural check with:

```console
python -m devtools.checks.isabelle_proof_index
```

The checker reads the actual session graph and theory headers. It rejects a
missing or duplicate registered theory, a theory unreachable from registered
session roots (including a disconnected import cycle), local session dependency
cycles, a reachable local theory (including imported helpers) without an
explicit `Thm_Deps.all_oracles` audit, and stale counterpart paths. External
Isabelle session parents remain allowed. This static inventory recognizes the
repository’s explicit null-oracle/error audit form; it does not execute ML or
certify a proof. Only a successful Isabelle build supplies that evidence.
`--json PATH` writes the complete generated index, including
direct imports, reverse imports, audited theorem names, each theory's first
scope statement, and the deliberately small set of implementation or executable
reference mappings. An empty counterpart list means that the theory is retained
as mathematics; it does not imply a production refinement.

The September 22 carry-quotient reduction adds two scoped connections in
`Reverse_Residuals`. [Threshold theory](../proofs/isabelle/shared/arithmetic/carry_dynamics/Shared_Decimal_Cocycle_Core.thy) · [Birth-tape theory](../proofs/isabelle/shared/arithmetic/carry_dynamics/Shared_Affine_Birth_Tape.thy)

| Theorem | Implemented consumer | Required input; what it does not construct |
| --- | --- | --- |
| `output_crt_threshold_exact`, `normalized_output_crt_threshold_exact` | `SourceCarryPorts` second-layer carry leaves | Complete normalized F5/parity output channels; arbitrary future output channels remain a constructor obligation |
| `last_five_births_erase_earlier_jet` | `PrimaryJetAffineMorphism` constant-right reduction | The same last five births on both sides; neither birth discovery nor a source-global safety threshold follows |
| `at_least_five_births_source_independence`, `annihilated_jet_future_consumer` | Primary-jet observations through subsequent supplied actions | At least five multiplication births in the nilpotent quotient; future births must be shared, and past safety guards are not discarded |

Both reuse existing lemmas and are included in their theory's oracle audit.
Build the owning session with
`python -m devtools.checks.release --suite proofs --session Reverse_Residuals`.
Serial proof evaluation keeps the same statements and checks every proof.

The generator-macro continuation additionally checks
`nonempty_generators_idempotent`, `f5_spatial_length_transport`,
`f5_spatial_alphabet_card`, `f5_spatial_macros_closed`, and
`f5_spatial_repeat_closed_form` in [Collatz_Harmonic_Ports](../proofs/isabelle/families/collatz/temporal_collatz/Collatz_Harmonic_Ports.thy). These use the
shared `carry_then_apply` law, moved from [`Reverse_196_Two_Port_Refinement`](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_196_Two_Port_Refinement.thy)
into `Reverse_Residuals` without changing its statement. Length-phase
transport is part of the spatial macro contract; 17 effects at different
lengths need not be the same set. Exact recursive occurrence minimization
and temporal source-only construction are not consequences of these laws.

Within `Reverse_Residuals`, [`Reverse_Uniform_Runs`](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Uniform_Runs.thy) now proves demanded spatial
carry-run output/exit, chronological spatial joins and digit-emission refinement.
The mapped implementation is the research Q95 plane evaluator. It does not
prove the missing reverse temporal normalizer or authorize CLI admission.

The focused sessions separate three independent branches from the larger temporal
suite:

- [`Cylinder_Radial_Algebra`](../proofs/isabelle/shared/ROOT) proves sparse radial certificate and binomial pivot
  algebra. Its comments explicitly exclude temporal closure and source
  admission.
- [`Cylinder_Forcing_Automata`](../proofs/isabelle/integration/temporal_cylinders/ROOT) proves the local decimal forcing alphabet and
  residue-carry scan laws, plus the carry-SLP polynomial append/repetition
  laws. [`Reverse_Centered_Future_Grammar`](../proofs/isabelle/integration/temporal_cylinders/temporal_forcing/Reverse_Centered_Future_Grammar.thy) also proves constant-run reset
  idempotence, first-reset emission, signed-reset telescoping and the exact
  `(z-10)Q` correction, supporting direct recovery from residue boundaries.
  These statements concern supplied spatial runs; they do not prove the
  complete executable temporal constructor or a bound on discovered boundaries.

- [Reverse_Growth_Admission](../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_Growth_Run_Admission.thy) derives `r <= 3*(q+1)` from the actual valid
  reverse/add trajectory and an edge potential. Its modulo-32 live-age
  corollary is a source theorem, not a grammar-size or pumping theorem.
  Verify with `python -m devtools.checks.release --suite proofs --session Reverse_Growth_Admission`.
  Its `source_four_step_no_growth` and `source_block_parity_forcing`
  corollaries establish that every admitted block of at least four steps
  loses its homogeneous F2 source contribution; `source_196_block_parity_forcing`
  specializes this to the seed-196 trajectory. The forcing's source dependence
  is preserved. These statements leave complete-cylinder and worklist
  refinement as separate obligations.

- `Collatz_Cylinder_Refinement` contains the finite cylinder, physical lift,
  cycle, source Hensel and inverse-three branches without the decimal temporal
  constructor dependency. [`Hensel_Cylinders`](../proofs/isabelle/shared/arithmetic/s_arithmetic/Hensel_Cylinders.thy) belongs to [`Shared_S_Arithmetic`](../proofs/isabelle/shared/ROOT);
  Collatz no longer inherits `Reverse_Residuals` just to access that generic
  theory. Its source/admission assumptions remain unchanged.

[`Temporal_Clock_Jumps`](../proofs/isabelle/integration/temporal_cylinders/ROOT) depends on all three sessions, so its aggregate build retains
their acceptance coverage. A proof change should build its smallest owning
session first. Release validation still builds the aggregate sessions. Every
session keeps `quick_and_dirty = false`, and theorem-level oracle audits remain
part of the theory sources.

Python reference code under `devtools` is independent evidence. The production
[import firewall](../tests/repository/test_proof_production_boundary.py) prevents
those references from becoming runtime dependencies. Failed powered-construction
and cutover tests remain release blockers; the proof index does not reinterpret
an arithmetic lemma as successful construction.

The shared balanced dyadic constructor now has an executable postorder model,
bounded exact memo, numerical source refinement and finite safety bridge.
The [theorem-to-runtime map](proofs/balanced-dyadic-refinement.md) identifies
each checked statement and the Python publication, retained-ID and cost
obligations it does not discharge. Its downstream family session is
[`Balanced_Dyadic_Integration`](../proofs/isabelle/integration/dyadic/ROOT); validation evidence is recorded by source
fingerprint in the weekly sprint.

[`Maximal_Run_Arithmetic`](../proofs/isabelle/integration/dyadic/integration_dyadic/Maximal_Run_Arithmetic.thy) adds exact homogeneous Collatz and Antihydra run
endpoints, source parity words and finite ledger guards to that session. The
named zero-to-one event lemmas contract a run and its terminating branch with
the exact endpoint and minimum prefix; no anonymous fiber supplies the source.
The refinement map states their production use and the separate run-discovery,
publication and complexity obligations. Root-sum coefficient arithmetic does
not discharge those obligations or an all-time safety theorem.

The [Dyadic_Balanced_Arithmetic](../proofs/isabelle/shared/arithmetic/s_arithmetic/Dyadic_Balanced_Arithmetic.thy) lemmas `arithmetic_leaf_same_cylinder` and
`arithmetic_leaf_block_compose` justify the finite arithmetic memo and its
transported block composition. They preserve complete finite effects, including
prefix minima. The shared production mapping above separates these numerical
laws from Python cache authority and general temporal pumping.

The shared [Dyadic_Source_Lift](../proofs/isabelle/shared/arithmetic/s_arithmetic/Dyadic_Source_Lift.thy) theory additionally proves
`dyadic_source_orbit_lower_bound` and `dyadic_high_fiber_excludes_small_states`.
Together with the existing word/endpoint lift, they justify the mathematical
conditions used by
[`dyadic_return_reuse.py`](../src/number_compiler/hashlife/execution/dyadic_return_reuse.py).
The cache must still check source/action bindings, exact residue and precision,
and singleton-cycle authority. Bounded adversarial tests cover that runtime
connection. A full Python worklist refinement and a general grammar-size bound
remain open. Aggregate release acceptance remains separate.

The September 22 source-macro additions extend that theory with
`source_macro_correct`: exact dyadic right-residue transport and binary
composition preserve the endpoint, gain and ordered generator word. Its
counterpart is `dyadic_return_transport.residue_macro`, shared by Collatz and
Antihydra. The recursive arithmetic specification is checked; equivalence of
the Python ledger/memo worklist is supported by differential tests, not yet a
complete Isabelle implementation refinement.

The [Reverse_Threshold_Cocycle](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Threshold_Cocycle.thy) lemmas `native_step_refines` and `native_macro_refines`
prove the native domain/F5/parity step and D4-based squaring equal the literal
pair recurrence. `native_terminal_emission_refines` separately covers the
normalized digit channels retained by each macro. These word semantics specify
the research rope gates; they do not establish rope-size compression or
production admission. No new axiom, skipped proof or theorem oracle is used.

The subsequent spatial residual normalization is specified in
[Reverse_Factored_Channels](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Factored_Channels.thy). `plane_cofactor_entry_refines` preserves complete
finite-function tables after simultaneous constant/alias substitution;
`plane_cofactor_undefined_exact` preserves undefined inputs;
`plane_complete_residual_bisimulation`, `plane_projection_elimination` and
`plane_constant_elimination` justify sharing equivalent spatial effects.
`plane_cofactor_spatial_split` and `plane_cofactor_interval` cover the interval
consumer. `automatic_sweep_charged_to_insertions` bounds one automatic memo
cleanup by twice the entries inserted since its preceding sweep, under the
stated doubling premise. These are local semantic/accounting lemmas, not a
temporal compression theorem or full Python worklist refinement.

[Cylinder_Innovation_Transport](../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Cylinder_Innovation_Transport.thy) specifies the seven symbolic innovation
node kinds and simultaneous primitive-atom substitution. The theorems
`innovation_substitute_semantics`, `innovation_substitute_identity`,
`innovation_substitute_composition` and `innovation_substitute_many_semantics`
establish its arithmetic meaning, including replacement environments that are
not recursively rewritten. The Python counterpart is
`SymbolicInnovationArena.substitute_many`. These statements do **not** yet
refine its normalized memo/worklist implementation, source admission, the
thirteen-channel complete return, or temporal grammar size.

Focused theorem checking does not close aggregate session acceptance. Current
session dispositions are recorded in the [release gates](release-status.md).

## Mahler safety and the Antihydra ledger

The gain receiver's `gain_descending_prefix_cut` proves that only the
first `min(T,w,T−j)` forcing terms contribute to coefficient `j` at
precision `2^w` when `j≤T`. `cyclic_positive_defect_modular` checks the
rotated signed offset and modular normalized projection once the source
supplies the motif, seams and defect divisibility. The implementation's
authenticated source bindings and dyadic block binomials have separate
executable controls.
[Gain receiving theory](../proofs/isabelle/shared/arithmetic/s_arithmetic/Gain_Receiving.thy) ·
[CLI observations](cli.md#selected-gain-coefficients)

`Antihydra` checks the six-state blank startup, the translated two-run
section at tick 11, and the arithmetic source beginning at `H = 8` with
ledger zero. The arithmetic release theorem owns the matching wheel
contract. The release gate compares the export bytes. The installed gate
checks the wheel resource and tests the Python entry points against the
recurrence. [Session registration](../proofs/isabelle/families/antihydra/ROOT) ·
[Startup section](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Macro_Grammar.thy) ·
[Arithmetic release theorem](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Arithmetic_Release.thy)

The section return theorems follow every read and write on the parameterized
tape. They give the next section and exact directional clocks for the even
and live odd branches, with no intervening section. For blank startup,
`antihydra_blank_safe_returns` realizes each safe arithmetic index, and
`antihydra_blank_first_physical_failure` places the first failed index at
the first F/0 without a move, overwrite, or clock tick.
[Section return theorems](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Section_Returns.thy) ·
[Blank-run refinement](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Return_Refinement.thy)
For every safe blank-derived index, `antihydra_blank_physical_summary`
gives the tape section and absolute head, with the sum and difference of
the directional clocks equal to the elapsed ticks and head displacement.
[Physical summary theorem](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Summary.thy)

The quotient-clock theorem checks the polynomial accumulated from the admitted
parity word. The ordered time law adds the next block at the transported value
and ledger. For a first failed return, the physical clock theory identifies
the last live value and the exact terminal head, tape and clocks.
[Quotient-clock theorem](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Cylinder.thy) ·
[First-failure and time composition](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Clock.thy)

The compact machine theorem encodes every literal table entry. The
first-visit normal form fixes symbols, state order and tape orientation
from the blank-start trace. The physical release export binds the
checked code and one complete finite result at return three, with
directional clocks and absolute tape coordinates. The release runner compares
the wheel file with the kernel export byte for byte. The installed verifier
checks the supplied file and its index without executing a run.
[Machine encoding](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Machine_Encoding.thy) ·
[Physical release](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Release.thy)

[`Mahler_Safety_Cylinders`](../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Safety_Cylinders.thy) extends `Antihydra` with real fractional safety,
64 exact six-step interval certificates, and explicit separation from ledger
safety. Its integer orbit is the existing Antihydra source owner. It proves
finite exclusions and necessary all-time conditions. The
`source_seven_not_Z` theorem excludes starts in `[7, 7.5)`, leaving a later
join to a safe tail unresolved. [Session registration](../proofs/isabelle/integration/antihydra_mahler/ROOT) · [Source-seven exclusion](../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Generated_Mahler_Safety.thy)

The same session includes
[`Mahler_Cyclotomic_Boundary`](../proofs/isabelle/integration/antihydra_mahler/mahler_safety/Mahler_Cyclotomic_Boundary.thy):

| Result | Assumptions / scope | Executable connection |
| --- | --- | --- |
| `mahler_source_signed_bridge` | Any natural source and finite length | Existing source skew projected by `SourceSafetyWorkspace.tail_boundary` |
| `mahler_current_tail_safe`, `mahler_current_tail_fail` | Explicit enclosure of one real tail | Strict/non-strict sign classification; not all-shift safety |
| `mahler_boundary_zero_run`, `mahler_boundary_one_run` | Supplied bit and natural repetition count | `extend_run` uses shared binary composition; source discovery is separate |
| `mahler_six_bit_boundary` | No adjacent ones in the six-bit word | Independent bounded source census; no global continuation assumption discharged |
| `mahler_six_survivor_tail_partition` | Existing finite six-step survivor set | Exact 15 positive / 3 boundary partition; enclosure is required for the real-tail corollary |
| `mahler_safe_all_extensions`, `mahler_fail_all_extensions` | Initial signed threshold inequality | Terminal current-tail queries stop refinement |

Python handle, worklist and resource accounting refinement remains outside these
algebraic theorems. The [research synthesis](research/antihydra-mahler.md#signed-current-tail-boundary)
and weekly evidence distinguish these scopes.

[`Mahler_Source_Transport`](../proofs/isabelle/integration/antihydra_mahler/ROOT) is a focused child session for exact symbolic
high-fiber routing, fractional-guard composition, source-selected diamond
events, source-repetition obstructions and spatial carry pumping. Its
theories retain the strict original safety predicate. The cylinder theory's
`centered_finite_cylinder_conjugacy` explicitly connects the centered source
to Antihydra's arithmetic orbit, including canonical residue wrap and the
transported high fiber. This theorem does not identify fractional safety with
TM ledger safety. Python uses the shared production skew algebra, but full
research-worklist/scheduler refinement remains open.

The [split-window theory](../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Split_Window.thy)
checks how to reconstruct a seed from two innovations given the inverse
witnesses. It proves the circular range and strict cutoff tests, including
zero and upper-endpoint handling. `window_traverse_range_exact` compares
minimum-based pruning with filtering all entries in an executable tree.
`window_index_prune` covers disjoint intervals. The current list implementation scans
the selected sorted ranges directly. The
[quarter-stream theory](../proofs/isabelle/integration/antihydra_mahler/quarter_stream/Mahler_Quarter_Stream.thy)
checks the shifted window, its disjoint wrap copy, and ordering and
multiplicity laws for rotated rows and heap transitions. The transition
laws require selection of a minimum head. Python heap operations,
allocation bounds and the end-to-end enumeration have differential tests.

For [finite exclusion](cli-antihydra.md#checking-a-finite-exclusion), the same
theory checks the greedy upper-bound transition, the first accepting
rank for monotone cutoffs and the absorbing empty interval. Rank lookup
requires an existing covering threshold. The native issuer checks that
each generated word has one.

The [eight-tick continuation laws](../proofs/isabelle/integration/antihydra_mahler/quarter_stream/Mahler_Quarter_Stream.thy)
explain how to combine several checks while keeping the tightest
upper bound. `mahler_atlas_table_step` carries the doubled fractional
correction through one more bit. `mahler_clipped_follow_exact` proves
ordered composition for nonnegative gains. For a positive inlet with
a rejected final bound, `mahler_clipped_first_nonpositive` locates a
first failing step with all earlier bounds positive. These algebraic
laws assume the supplied bit actions. Native low-byte indexing, limb
arithmetic and the complete packed scan have differential tests.

The [six-tick suffix laws](../proofs/isabelle/integration/antihydra_mahler/quarter_stream/Mahler_Quarter_Stream.thy)
separate the low coordinate from the rotating high six bits.
`mahler_suffix_rotation_delta` recovers the suffix shift.
`mahler_two_bucket_nonwrap` and `mahler_wrapped_two_windows` bound
the possible groups. `mahler_occupancy_rank_lookup` and
`mahler_occupancy_rank_injective` check the Boolean directory model.
`mahler_occupancy_filter_complete` preserves order and multiplicity
when the preliminary filter admits every exact match. The native
population counts, links and source enumeration are tested separately.

The [integer prefix walk](../proofs/isabelle/integration/antihydra_mahler/quarter_stream/Mahler_Quarter_Stream.thy)
numbers the possible upper bounds by the number of matched digits.
`mahler_kneading_scaled_step` checks the three cases of a smaller,
equal or larger digit. `mahler_kneading_matched_rank_substitution`
relates the matched step to the scaled numerator at its new depth.
The native code checks that each such terminal bound appears in its
ordered rank list. These checks do not formally verify the C++ lookup.
`mahler_incremental_residue_final_mod` gives the arithmetic identity
for the separately timed incremental alternative.

For the [raw suffix](research/antihydra-mahler.md#reading-a-raw-suffix),
[`antihydra_raw15_split_phase` and `antihydra_raw15_half_flip_transport`](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Dyadic_Borrow_Refinement.thy)
establish the factorization for `k ≥ w` and transport a supplied dyadic
half-turn to a decimal leading-digit change. The runtime verifies the
period at the selected width. The shared
[`raw15_dyadic_minimal_order`](../proofs/isabelle/shared/arithmetic/carry_dynamics/Fifteen_Raw_Carry_Period.thy)
proves the exact order of 15 modulo `2^w` for `w ≥ 5`. The Python
implementation and the period of a projected matrix require separate
checks.

The [dyadic borrow refinement](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Dyadic_Borrow_Refinement.thy)
proves the product carry decomposition and subtraction at two ordered cuts.
`antihydra_blank_safe_dyadic_borrow` connects a cut to a reachable blank
section under a safe ledger prefix. The valuation-one and consecutive-odd
lemmas justify the fractional shortcut on an admitted first step. Neither
result turns a fractional guard into a ledger certificate.

The [Mahler_Conditional_Halt theory](../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Conditional_Halt.thy)
proves `mahler_z_safe_first_negative_ledger` for a positive centered orbit,
a finite initial balance and an all-future Z-safe real tail.
The [literal halt theory](../proofs/isabelle/integration/antihydra_mahler/mahler_transport/Mahler_Literal_Halt.thy)
connects a compatible live join to the first machine halt. The
[research guide](research/antihydra-mahler.md#a-conditional-result-for-z-safe-orbits)
explains the hypotheses, their connection to the machine, and the open
source-seven question.

The same session's `mahler_spatial_low_block_transport` and
`antihydra_centered_spatial_low_block_transport` connect spatial multiply-by-three
carry/output to the existing centered arithmetic step and its divide-by-two
boundary. They quantify over the high source part, without substituting a
spatial observer for source authority. The production comparison is
[`test_mahler_f5_production_bridge.py`](../tests/validation/proofs/test_mahler_f5_production_bridge.py);
it uses the shared Collatz carry/F5 owner and Antihydra arithmetic cylinders.
F5 table refinement, temporal grammar closure and non-halting remain separate.

## Joint-adic arithmetic and history-free projections

The shared session now includes:

| Theorem | Exact scope | Executable counterpart |
| --- | --- | --- |
| `shared_integer_fiber_rebase` | Origin and stride divisibility give an exact integral affine fiber action | `integer_dyadic_fiber_action` and its production endpoint consumer |
| `source_macro_projection_correct` | The recursively defined endpoint/gain pair equals the existing source macro projection without constructing its label list | Shared dyadic endpoint/gain semantics; Python worklist/seals not refined by this statement |
| `source_macro_projection_constant_gain` | Constant branch gain gives the corresponding power | Antihydra arithmetic branch gain 3 |
| `six_step_constant_three_lift` | Six steps transport a source lift of 64 to a target lift of 729 | Fixed six-step centered arithmetic, not six accelerated odd events |
| `block_three_adic_high_fiber_forgetting` | `3^(6*b)*fiber mod 3^h = 0` for `h <= 6*b`; the six-step theorem is its specialization | Finite modular projection; the integer high fiber remains |

The family source-lift interpretations already discharge their one-step laws.
The new results do not prove source discovery is logarithmic, identify observer
equality with source authority, or establish an all-time safe/fail invariant.
The `Shared_S_Arithmetic` session's oracle audit includes these lemmas.

The [dated shared record](sprints/week-of-2026-09-20/shared.md) retains the
earlier validation history. Focused results do not replace all-session release
acceptance.

## Complete finite-interface admission

[Reverse_196_Complete_Interface_Substitution](../proofs/isabelle/integration/temporal_cylinders/temporal_clocks/Reverse_196_Complete_Interface_Substitution.thy)
models complete partial images. `canonical_partial_guard_extensional` identifies
undefined and false rejection guards; `saturated_image_chronological_composition`
connects simultaneous output substitution with chronological partial application.
`complete_image_right_congruence` assumes equality of complete functions, not
agreement at one occurrence. The bounded divergence witnesses state that distinction.

The Python connection is `BitFunctionArena.complete_transform`: admission is
totalized before canonical publication and checked before composition. Exhaustive
one-bit partial-action tests check future composition and D2/D4/D8 without
midpoint evaluation. These tests and lemmas do not construct recursive Q95
source images, establish circuit-size bounds, or refine the complete Python
worklist. Additional observers outside the output tuple cannot authorize a
successor merge.

Owning session: `Temporal_Clock_Jumps`. Run
`python -m devtools.checks.release --suite proofs --session Temporal_Clock_Jumps`.
The [weekly record](sprints/week-of-2026-09-20/reverse-add.md#temporal-patch-cutover-audit)
separates its timed-out build from the checked exact-body focused diagnostic.

## Completed spatial streaming

[Reverse_Cylinder_Range_Geometry](../proofs/isabelle/families/reverse_add/reverse_length/Reverse_Cylinder_Range_Geometry.thy) proves `spatial_branch_range_refines_point`. The lemma states
that a cropped spatial branch stream uses the same sibling-boundary transport
and right-coordinate rebasing as point observation.
`spatial_branch_range_emission_count` gives exactly `hi - lo` emitted values.
The executable correspondence is `RecursiveCoordinateMorphismArena.iter_observe_range`;
its input must be a completed spatial image. Temporal witnesses are rejected,
including witnesses in undemanded siblings. The theorem does not prove temporal
closure, source extent, the iterative Python worklist or its complexity bound.

The registered [`Reverse_Cylinder_Length_Refinement`](../proofs/isabelle/families/reverse_add/ROOT) session owns the focused
theory. The shared runner enforces the repository session policy described in
the [validation guide](development.md#reproducible-release-commands).

## Dyadic reversal readouts

These proofs concern exact observations modulo powers of two. The CLI exposes
the observation as `arithmetic.modular` with kind `dyadic`. The seed-one
`2rev10` route uses source-issued corrections when admitted. The `5rev10`
opt-in term method and the Q19 issued-row readout have their own executable
controls. [CLI dispatch](cli.md#dyadic-residue-queries)

| Registered proof | Scope |
| --- | --- |
| [Double Reverse dyadic readout](../proofs/isabelle/families/double_reverse/temporal_double_reverse/Double_Reverse_Dyadic_Readout.thy) | The four-tick affine law under its phase and carry hypotheses, and disappearance of the initial term modulo `2^18` after four blocks. The seed-one suffix certificate is checked by its executable admission. |
| [Five Reverse dyadic readout](../proofs/isabelle/families/five_reverse/five_reverse/Five_Reverse_Dyadic_Readout.thy) | The exact two-tick numerator identity and the precision needed for exact division on an admitted row. The bounded consumer checks width changes before applying the identity. |
| [Q19 Laurent refinement](../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Laurent_Producer_Refinement.thy) and [source growth admission](../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_Growth_Run_Admission.thy) | The directional correction law and the supply of quiet ticks on the admitted outer-edge relation. The bounded consumer requires issued width and carry witnesses. |

[Reversal product synthesis](research/rev10.md) · [Reverse/add synthesis](research/reverse-add.md)

## Octal XOR source laws

The octal proof session checks the bit-plane rotor's cubic identity,
sector cancellation and the reduced four-step recurrence for the
abstract two-sheet action. It also checks the multiplier-3 startup,
the disjoint-bit shift, and two-tick cancellation under the stated
reflection equations. The physical width, reflection alignment and
digit guard derivations are documented with the readout. Independent
literal controls exercise the Python admission paths.
The same session checks `xor_oct_block_append`,
`xor_oct_pair_block_append` and `xor_oct_mul_exact` for ordered spatial
actions. These list-level laws determine the output and carry across a
join from aligned input digits. The session also checks nonzero extent,
high carry placement, and how physical trimming determines the next
reflection's width. `xor_oct_reflected_block_append` checks the opposite
order of the reflected sweep. `xor_oct_reflected_width_transport` locates
the old column seen from the next normalized chart after a width change.
Refinement from canonical integer reversal and the runtime grammar to this
list model remains open.
[Octal XOR theory](../proofs/isabelle/families/xor_rev8/xor_reverse_octal/XOR_Reverse_Octal.thy) ·
[Session registration](../proofs/isabelle/families/xor_rev8/ROOT) ·
[Readout derivations](research/xor-rev8.md)

For a sparse tripling train, `xor_contact_successor_window` checks the
next digit and reverse carry reset for the 42 listed five-column windows.
`xor_contact_clearance_for_intermediate_pairs` proves that the initial
and final frame guards imply clearance at intermediate pairs. The runtime
checks the window language from the accepted source masks. The connection
between the runtime source scan and the list model remains unformalized.
[Octal contact theory](../proofs/isabelle/families/xor_rev8/xor_reverse_octal/XOR_Reverse_Octal_Contact.thy)

## Comma arithmetic and source-cycle release

The [`comma_source_cycle_release_checked` theorem](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy) checks the global root,
the unique source-20 stream, the ordered live cycle, the compiled writer, and
the exact weighted cut and elapsed-step equations.
[Session registration](../proofs/isabelle/families/comma/source_cycle/ROOT)
The registry binds the native export to its packaged source-cycle v4 artifact.
The [Comma release gate](../devtools/cutovers/README.md) describes the guarded
proof dependency, native export, and installed-wheel checks.

| Proof area | What it checks |
| --- | --- |
| [Child cylinders](../proofs/isabelle/families/comma/shared/arithmetic/comma/Comma_Child_Cylinder.thy) and [decimal parents](../proofs/isabelle/families/comma/shared/arithmetic/comma/Comma_Decimal_Parent.thy) | Decimal carry and child equations, guarded phase steps, and predecessor descent to the finite root classification. |
| [Compiled writer](../proofs/isabelle/families/comma/source_cycle/writer/comma_source_cycle_compiled_writer/Comma_Source_Cycle_Compiled_Writer.thy) and [global safety](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_global_safety/Comma_Source_Cycle_Global_Safety.thy) | Ordered source-bound programs at all 314 cycle points and the global source-cycle safety obligations used by the release theorem. |
| [Export contract](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_export_contract/Comma_Source_Cycle_Export_Contract.thy) | The checked representation carried by the release asset. |
| [Repeated Entry release](../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy) | The unique source-20 stream reaches the Entry at exponent `929 + 924*k` for every wrap. The signed affine and carry laws give its guarded cuts. A separate receipt binds this scope to the v4 bytes. |
| [Signed packed Entry bands](../proofs/isabelle/families/comma/source_cycle/writer/comma_packed_entry_band/Comma_Packed_Entry_Band.thy) | Ordered signed quotient and remainder composition, fixed carry for a closed repeated action, and the exact bounded-edge and uniform-span output on the admitted source-20 Entry. |
| [Mixed rational Entry bands](../proofs/isabelle/families/comma/source_cycle/writer/comma_mixed_rational_band/Comma_Mixed_Rational_Band.thy) | Exact normalization of the signed subtraction and its carry, and composition of four identical source words through the settled carry. |
| [Bounded decade regression](../proofs/isabelle/families/comma/bounded_decade/receipts/comma_bounded_decade_regression/Comma_Bounded_Decade_Regression.thy) and [level 2 lookups](../proofs/isabelle/families/comma/bounded_decade/joins/comma_bounded_decade_regression_level2/Comma_Bounded_Decade_Regression_Level2.thy) | Retained finite decade-occurrence checks with their stated premises. These sessions sit outside the release dependency graph. |

The [research guide](research/comma.md) explains the decimal rule and weighted
queries. The [generated proof inventory](../devtools/checks/isabelle_proof_index.py)
gives the registered imports and theorem names.

## Comma proof-cache identity layers

The earlier cache audit is preserved in the
[curated research archive](archive/research/superseded-approaches.md#comma-proof-cache-identity-layers).

## Comma return induction without rank tables

The earlier return-induction work is preserved in the
[curated research archive](archive/research/superseded-approaches.md#comma-return-induction-without-rank-tables).

The 2rev10 rational evaluator checks each proposed decimal digit against its
source remainder before using it. Repeating values use the first returning
remainder, and terminating values keep their original decimal scale. Isabelle
checks the associated arithmetic and periodic-field results. The executable
checks and API tests provide evidence connecting those results to Python. They
are not an Isabelle proof of the Python program.

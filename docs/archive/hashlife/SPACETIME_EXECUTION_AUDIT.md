# Demand-driven spatial execution audit

The representation checks and the logarithmic-execution requirement are separate gates. The earlier v5 release passed the representation gate but did not satisfy the execution requirement. This audit keeps the performance release blocked while either measured work/space exceeds its stated envelope or an output-complete temporal successor-closure implementation is missing.

## Confirmed findings

- The certified adapters lowered the compiled operator to a step count. Their nonlinear temporal schedules were not applications of a successor-closed temporal action.
- Reverse growth discovery scanned whole widths, and most carry reuse occurred at two-cell occurrences after substantial symbolic dependency traversal.
- Collatz repeatedly flattened composed programs into a primitive streaming pipeline and scanned whole transformed widths for event observations.
- Identical point requests repeated low-level work. The previous warm check only required unchanged branch discovery, which did not detect that replay.
- Compiler composition keys used structural descriptions instead of already admitted scoped child IDs.
- Original source quadtrees were retained but their canonical node identities did not consistently drive application work.
- Reported cursor bounds omitted other transient stacks, dependency collections, and program-port populations.

## Implemented shared changes

Compiler composition assigns scoped canonical child IDs before looking up a parent. Publishing new atoms and a parent uses one reservation across the program array and interner. Family certificates now check the actual kernel DAG and terminal order, as well as semantic identity and exponent; an identity-plus-normalization program cannot receive a reverse certificate.

The application boundary retains and validates the compiler's actual root handle. One bounded response register uses that handle and the requested coordinate before entering the evaluator. It holds at most one scalar, replaces the prior response, reserves before evaluation, and releases on failure or eviction. It is not a coordinate-indexed output field. A→A response reuse is reported separately from A→B→A evaluator reuse.

Original-source queries now use the registered source geometry. Generic finite-interface transfers key aligned source parents by scoped operator ID, source tile ID, side, and incoming state ID before visiting their cells. Foreign source geometry is rejected before application retention.

The rotated review found and fixed additional admission/accounting gaps: unsupported or cyclic imports now reject before retaining a valid sibling; certificates reject mixed alphabets; invalid generic sources reject before reservation; explicit index limits tighten a caller-supplied ledger instead of being ignored. Original-source authority can run its validated allocator inside a point query, but can no longer lend an unrestricted construction scope to caller code.

The final independent pass also reproduced and fixed three boundary defects. Copying a certificate could retain its issuer marker while relabelling the family; certificates now carry immutable issuance claims and validate every claim before dispatch or temporal-key access. Generic program admission now rejects mixed-base or mixed-blank children before any publication. Source-tile queries validate geometry and bound the requested level against the existing root before computing a power of two, so an invalid million-level query cannot allocate a proportional temporary integer.

## Spatial evaluator changes

Reverse growth requests follow the needed terminal carry region instead of scanning every interval in a generation. Demanded dyadic parents compose canonical child effects, and warm parent hits skip child evaluation. Original-source parents use source tile identities. Parents are retained only when requested, including requests arising across identity suffixes; knowing two siblings no longer eagerly publishes all their ancestors. Transport coefficient enumeration stops at the support relevant to the requested coordinate.

Collatz uses canonical range effects and source tile identities, fuses a multiplication and following shift into one symbolic stage, and uses bounded eight-cell finite-port kernels below dyadic parents. Known first/last-nonzero witnesses can answer points without replaying the kernel. A covering parent can answer a truncated event query only when its nonzero support fits that query's extent; the rotated review caught and fixed a cold/warm disagreement in this condition. Unrequested ancestors are not retained.

Independent Collatz range evaluators now issue effect IDs in distinct arenas even when they share an application. Previously their separate interners could assign the same owner/kind/local-ID triple to different functions. Cold and warm regression tests reject these foreign handles before lookup or accounting changes. Source-tile audits check actual membership in the owning geometry, rather than incorrectly comparing globally non-recycled tile IDs with an index's node count.

The Collatz event fallback still scans the event's finite width, and initializing a leaf kernel still creates a transient port for each applicable program stage. Those populations and visits are counted. They are not bounded independently of program depth, and they are not temporal macrocell jumps. No exact future digit tape, carry-row slab, or large affine-offset integer is introduced by these changes.

## Temporal limitation

Retaining a compiled root and caching its last response does not make the arithmetic adapter a temporal HashLife jump engine. The compact compiler DAG represents the operator's syntax. A complete carry boundary function represents only a spatial transfer and its permitted observations.

For example, decimal pair words `(2, 2)` and `(4, 4)` have the same complete two-cell carry effect. Their normalized outputs and their next pair fields differ. Consequently that carry-effect ID cannot identify their output-complete temporal action. A regression verifies this counterexample rather than treating the small number of spatial classes as a temporal closure proof.

No source-independent, output-complete successor-closed temporal action has been established for these adapters. Unknown branch discovery remains a separate algorithmic obligation. The performance gate must remain blocked until that obligation and the measured scaling requirements are met; passing correctness and representation tests does not clear it.

## Cold execution measurements

The historical fresh-process matrix checked exact outputs against independent
scalar oracles and reconciled ownership. The timing work overlapped other
validation and was not a controlled wall-time comparison. Reverse/add still
observed a branch for each sampled generation, so the measured bounded state
did not establish logarithmic cold execution.

## Fixed-source noncycle Collatz probe

A separate noncycle stress case used the same source `(1 << 513) - 1` for
each horizon. Its first 128 odd events have valuation one, checked by an
independent scalar oracle. The inspected results were exact with reconciled
ownership. This bounded case did not establish arbitrary-source closure.

## Validation

Final repository validation is recorded after its run finishes. Counts of compiler syntax nodes or spatial carry classes are not substitutes for execution measurements, and passing correctness or representation validation does not accept this performance release.

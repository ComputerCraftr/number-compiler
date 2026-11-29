# Follow-up representation audit

This is the historical v3 record. The [production transfer-boundary audit](PRODUCTION_TRANSFER_BOUNDARY.md) addresses two gaps found afterward: callable exact slab/tape engines remained in the production namespace, and a transient carry memo could retain an entire small future row. Its v4 evidence supersedes this record without changing the historical measurements below.

This audit addresses the seven findings in the follow-up review and additional bypasses reproduced while implementing the fixes. It strengthens the representation and accounting boundary; it does not establish a successor-closed temporal quotient or logarithmic cold execution.

## Findings and fixes

| Finding | Enforced boundary and regression coverage |
|---|---|
| Nonbinary public Collatz points could lower a complete endpoint | Radices 3, 6, and 12 use lazy division programs. Tests poison `digits()`, `materialize()`, and endpoint lowering, including an adversarial 255-bit input. |
| Exact global interning retained discarded outputs | Exact tiles use weak structural interning with monotonic, non-recycled IDs. A fresh-process lifetime probe checks that explicit endpoint nodes disappear after their owners are collected. The computational `_UNIFORM_SYMBOL` cache is removed. |
| A finite kernel retained a mutable transition callback | `FiniteKernel` snapshots every transition during construction and executes its immutable table. Frozen finite block definitions use a versioned behavioral identity. Digest matches are followed by exact structural equality; collision tests prevent semantic aliasing. |
| Canonical IDs could be recycled or mutated | Public program collections expose immutable views. Canonical factory sequences are append-only. Scoped handles validate owner, kind, range, and registered object before warm lookups and shortcut paths. Mutable memo bindings can be evicted without recycling canonical identities. |
| Several bounded limbs could hide a future integer | Aggregate payload inspection follows nested containers, DAGs, and suspended generators. Approved semantic records validate every nested field, state domain, operation, and handle type. Tests inject four limbs into every field across the approved record templates, including forged finite-state and geometry wrappers. |
| Self-registration could miss retained stores | Production execution stores are created by the ledger factory. An independent walk starts at live execution objects and examines fields, slots, callbacks, closures, proxy backing stores, helper objects, and class-level caches. A structural regression rejects persistent bare caches in execution owners. |
| Lowering-only guards missed direct or transient exact-tree construction | Point and width observers run under a source-read scope checked by low-level exact-tree constructors before warm lookup. Original-source construction authority is issued before a point request and bound to the original input. A point callback cannot mint new source or endpoint authority. |

The allocation boundary also rejects direct built-in `dict` and `list` descriptor bypasses: ledger stores wrap private containers instead of inheriting from them. Public iterators cannot expose canonical backing lists, and execution stores reject serialization hooks that exposed their private containers. Batch insertions require sufficient prior reservations before changing any entry. Store ownership metadata cannot be reassigned, deleted, or reinitialized.

The semantic/runtime distinction is explicit. Primitive definitions and `ComposedBlockDefinition` are immutable and cacheless. The legacy `ComposedBlockEffect` interface remains an explicit runtime context; the public point compiler imports its immutable definition into the current index and does not retain that context. Unsupported custom primitives and subclasses cannot enter through a warm semantic-key hit. Generic admission checks every descendant by object identity before allocating retained resources or consulting semantic aliases.

## Accounting and scope

The term creates its ledger before compilation and passes that ledger into the eventual index and child arenas. Factory provenance and actual container contents are checked independently of payload callbacks. Ledger bookkeeping is traversed but is not counted as memo slots or retained program nodes. Those units are not byte-accurate Python memory measurements.

The arithmetic audit distinguishes exact source data, geometry/exponent metadata, immutable kernel constants, bounded finite-state transfers, and numeric payload. It is an executable conservative representation check with negative controls, not a general proof of information provenance for arbitrary Python code.

Point radix ports support radices through `2**63`; larger point radices raise an explicit unsupported-interface error. Explicit full-output conversion retains arbitrary-radix support. Cold nonlinear branch discovery may remain O(N), and explicit output lowering remains proportional to the output requested.

## Validation artifacts

The historical focused adversarial selection and full test suite passed at
the recorded v3 checkpoint, alongside Ruff and strict mypy. The checks covered
ownership, stale handles, exact-source authority, publication and resource
accounting. This validation does not establish logarithmic cold execution.

## Cold measurements

The fresh-process historical matrix matched independent scalar oracles and reconciled ownership. Reverse/add branch discovery and bounded arithmetic still grew with the sampled horizon; this did not prove source-independent temporal closure.

# Shared actions, cylinders, and resource ownership

## An action in plain language

An action summarizes how a source changes. For example, applying
`x → 2x+1` and then `x → 3x+4` has the combined result
`x → 6x+7`. Combining summaries in their physical order lets a consumer
reuse work while keeping the source and boundary conditions attached.

The shared algebra checks chronological composition and pullback laws for
admitted actions. For instance, the two actions in the example give 13 when
started at 1, as does their combined action. The scheduler and ledger own
publication and reuse. Each family supplies the source admission and
construction bounds for its own observation. [Checked composition laws](../../proofs/isabelle/shared/arithmetic/s_arithmetic/S_Arithmetic_Skew.thy)

A cylinder is a set of possible inputs that share a fixed initial part. For
example, all integers with remainder 1 modulo 4 share the same two lowest
binary digits. A source guard records when an action is valid for such a set.

## Reading guide

- The example above shows ordered affine composition. [Composition versus
  construction](#composition-versus-construction) explains what a summary
  needs from its source.
- [Shared execution model](#shared-execution-model) and
  [checked shared algebra](#checked-shared-algebra) describe the current
  ownership and theorem scope.
- [Counterexample scope](#counterexample-scope) and
  [memo authority](#memo-authority-and-accounting-audit) explain which
  observations and bindings must survive reuse.

[Current release gates](../release-status.md) own validation status.

## Profiler and cache authority audit

Profiler setup and diagnostics belong in the [development guide](../development.md#resource-controlled-diagnostics).
Historical timings measure specific observers and checks; they do not establish
a family construction bound. Warm projections must authenticate their backing
source payload just as cold demands do.

[Implementation and validation record](../sprints/week-of-2026-09-20/shared.md#profiler-and-cache-authority-audit).

## Shared execution model

Two machine states can share one label when every allowed next move gives
matching answers and takes both states to another pair that can share a label.
Repeating that check gives the same answers for any finite sequence of moves.
This is the idea behind a bisimulation. For example, two digit blocks can give
the same outgoing carry while producing different digits. A machine that only
reports the carry may group those blocks, while a digit reader must distinguish
them. [Carry-domain examples](../architecture/carry-domain-quotients.md)

The compiler records the source domain, the legal moves, and the outputs each
consumer can read. To use a quotient as machine state, the implementation needs
a proof that both admission and successors respect the grouping. The selected
observer determines which answers that proof preserves.

## Checked shared algebra

[`S_Arithmetic_Skew.thy`](../../proofs/isabelle/shared/arithmetic/s_arithmetic/S_Arithmetic_Skew.thy)
proves associativity, identities, and transport for the shared skew record.
[`Skew_Cylinder_Observers.thy`](../../proofs/isabelle/integration/etale/etale/Skew_Cylinder_Observers.thy)
proves observer/composition, clock-offset, S-arithmetic product, physical tick,
and demand-pullback laws. These theorems assume the supplied actions and
observers satisfy their definitions; they do not construct a family source.

[`Dyadic_Source_Lift.thy`](../../proofs/isabelle/shared/arithmetic/s_arithmetic/Dyadic_Source_Lift.thy)
proves source lifting with extra precision under the positive-precision label
and step premises. Exact-precision lifting is a corollary for an already
admitted source word.

The production resource ledger owns retained nodes, tables, metadata, and
temporary work. Constructors preflight degree, length, and integer-bit growth;
interrupted work may retain only complete canonical objects with charged
ownership. Foreign, stale, or mutated handles are rejected before reuse.

Complete finite actions identify output functions and a total admission
predicate on the declared ports: undefined and false guards both reject.
Every future-relevant channel must be an output; separately retained observers
do not participate in successor identity. Extensional equality is a congruence
for complete partial-function composition. Constructing that function on a
recursive source region, and bounding its normalization, remain separate work.
See the [finite-interface proof scope](../proofs.md#complete-finite-interface-admission).

### Finite face contraction and recursive packet recovery

[Binary face contraction](../../src/number_compiler/arithmetic/automata/pointed_cauchy.py)
starts from one state and accepts at most 4,096 layers. Edge maps must be
integral, linear and independent of the deformation variable. The evaluator
works modulo $p^s$ for $p$ in $\{2,3,5\}$ and $1\le s\le4097$. After removing
common powers, a support gap of at most three uses a finite Cauchy plan.
A wider gap invokes the charged evaluator directly at $w=1$. Zero
interpolation nodes therefore says nothing about the cost of that evaluation.
[Lucas tensor elimination](../../src/number_compiler/arithmetic/automata/lucas_tensor.py)
bounds the width of intermediate factors separately.

The [October 25 quantitative contraction argument](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)
deforms packet interactions $W_{xy}(T)$ and uses integrality to recover the
answer from truncated local expansions (Hermite jets). In its notation, at
valuation $i$ the jet length is $h\max(0,u-i)$. A nonempty jet uses precision
$p_t=p+8hD_t+8M(a+1)$. The analysis depends on recursively shrinking groups
and a depth-first schedule. Evaluating a finite graph at one endpoint neither
constructs those child contractions nor establishes their precision bounds.

For a reversal source, a packet would have to preserve both ordered seam
responses for every legal inlet, including phase, width, trim and minimum
clearance. The return check must reconstruct an admitted successor and match
the physical output at the cut. For a continued fraction the corresponding
output is the matrix action in digit order. Matching the set of factors
alone loses that order. A recursive implementation would also have to prove
that child groups shrink and charge acquisition, precision and live storage.

The [formalization scope](https://github.com/openai/math/blob/main/lean/docs/378.md)
distinguishes two fixed-width counting bounds. Up to polynomial factors,
Lean proves $2^{O_k(n(\log\log n)^2/\sqrt{\log n})}$ time and polynomial
space for canonically encoded $k$-CNF. The manuscript gives
$2^{O_k(n\log\log n/\sqrt{\log n})}$ time, improving to
$2^{O_{k,D}(n/\sqrt{\log n})}$ for at most $Dn$ clauses. Neither bound
applies to the finite source operations above.

## Composition versus construction

Append, repeat, and binary powering laws prove how supplied summaries compose.
They do not bound discovery of the source word being summarized. This
distinction applies to reverse/add pair residues, Collatz branch words,
Antihydra parity words, prime windows, and special-number terminal products.

The shared scheduler can reuse authenticated source fragments and publish
selected observations. Each family still owes its own source constructor,
coverage theorem, and successful resource bound. An unavailable family
certificate must return `unknown` or an explicit refusal; it may not call an
unbudgeted classical fallback.

## Counterexample scope

- Different support offsets with the same endpoint and weight disprove that
  particular quotient, not all source cylinders.
- Phase-neutral actions can still differ on later observations; phase equality
  alone is not admission.
- A supplied-word monoid may be exact while source discovery remains linear.
- Cleanup, dead-owner removal, and faster imports improve implementation health
  without satisfying a mathematical release gate.

The family papers below state the additional premises and open constructors.

## Memo authority and accounting audit

Cache identity includes exact scalar types, source/action bindings, precision
and the complete consumer declaration. Publication seals and generation-bound
leases authenticate reuse independently of memo keys. A projection hit cannot
authorize a successor image, and resetting a cache invalidates its authority.

Identity and lifecycle correctness does not by itself prove a temporal
quotient or a constructor work bound. The dated record describes the concrete
audit and repairs.

[Implementation and validation record](../sprints/week-of-2026-09-20/shared.md#memo-authority-and-accounting-audit).

## Construction scope

Action composition does not supply a universal family construction bound.

[Implementation and validation record](../sprints/week-of-2026-09-20/shared.md).

## Eager-work audit scope

Avoiding repeated validation, observer folds and allocation is an implementation
improvement. It does not remove the source discovery or complete temporal
constructor obligations described above. Accounting must include admission,
failed work, retained support and explicitly demanded output.

[Implementation and validation record](../sprints/week-of-2026-09-20/shared.md#eager-work-audit-scope).

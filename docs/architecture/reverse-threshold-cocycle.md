# Decimal threshold cocycle and contextual composition

Reverse/add writes a number backward and adds it to the original. For example,
12 becomes 33. This note studies ways to track the value and incoming carry
for a digit group as the operation is repeated.

Scope: **retained bounded research design, not the current production constructor**. Its algebra and experiments remain useful; descriptions of execution below refer to that historical prototype. The current [reverse/add synthesis](../research/reverse-add.md) identifies the implemented owner and unresolved temporal grammar.

The exact endpoint carrier can store `(Gamma, alpha, epsilon)`, where alpha is
modulo five and epsilon is decimal parity. The old Boolean-half coordinate is
recovered by `beta = epsilon XOR (alpha mod 2)`. Both value coordinates now
normalize by adding the domain-derived incoming carry. The F2 homogeneous
transport is zero after any no-growth doubling; otherwise its growth powers
factor by characteristic-two Frobenius. F5 and F2 affine composition share
one output-forcing implementation.

`CocycleReverseCarrier` keeps the three canonical plane grammars separate.
Its successor is a primitive endpoint computation, and reports that fact. It
computes the decimal threshold once, then derives the next domain from that
threshold and the additive residue. This endpoint API does not publish a
public temporal-cache key or certify powered 196 closure.

## Local nonlinear identity

`ThresholdCocycleArena` builds the primitive decimal addition carry from the
canonical scalar arithmetic owner. `ThresholdCocycleResidualID` identifies a
Boolean finite function through the existing canonical decision-function
arena. Its declared input context and definedness are part of equality.
Residual roots are interned and charged to the resource ledger; resolution
rejects uninterned roots and foreign finite-function handles.

`precompose` substitutes two F5/parity morphisms into the primitive consumer.
A local CRT representative is bounded to a single decimal atom, never a
materialized spatial digit field. Argument order and construction history do
not survive extensional normalization. `restrict` intersects the admitted
context. `compose_temporal` substitutes every after-context port and retains
the before-context's definedness. Omitting a changed context port is rejected.

EQ stays separate from the cocycle: it means alpha=4 and epsilon=1 in the
additive output. The impossible combination of this residue and kappa=1 is
undefined, since two decimal digits cannot sum to nineteen. Equal carry
functions do not imply equal EQ functions or equal complete future states.

## Complete contextual temporal actions

`CocycleTemporalArena` composes complete finite interfaces. Every action
contains typed input ports, their simultaneous output functions, endpoint
cocycle residuals, and a common admissibility function. That common predicate
includes the definedness of every output, even when a later consumer ignores
one. Composition pulls back the later predicate and all outputs through the
earlier outputs, then normalizes. Intermediate values remain functions;
there is no loop over primitive generations or point evaluation.

The event count is diagnostic execution metadata, excluded from semantic
function equality. Equal extensional actions can represent different powers.
The input signature remains part of identity: the API does not infer absent
boundary/extent ports or prove that a caller's finite interface closes under
unbounded arithmetic growth.

The bounded reverse/add research compiler uses an explicit capacity and
variable width. Overflow is undefined, and this condition survives squaring.
It constructs an unbound function before a seed is supplied for indexed
oracle observation. This exposes the cost of retaining a complete finite
spatial context; it is not a recursive spatial context quotient. Its optional
reversal-orbit interface stores only the leading half of each symmetric
field, reconstructing logical inputs by shared width-conditioned aliases
before the carry functions are built. Odd centers require even parity. Both
interfaces retain extent and padding in their complete temporal contract.

There is an indexing requirement at growth. With normalized source digits
`D` extended by the new digit one, output i is `D[i] + D[m-i]`. The reflected
incoming carry must be retained. Replacing the second term by the forward
normalized `D[i-1]` is wrong: `(16,16)` normalizes to `(6,7)` and its growth
interior is `7+7=14`, not `7+6=13`.

## Evidence boundaries

The [threshold cocycle theory](../../proofs/isabelle/families/reverse_add/reverse_residuals/Reverse_Threshold_Cocycle.thy)
uses the checked scalar CRT and carry identities to refine emission,
growth, the encoded pair-field step, and its finite iteration. Its
oracle audit checks the exported results. Python publication and compact
recursive construction for seed 196 remain separate obligations.

The temporal control `(x,y) -> (x+y mod 10,y)` has the exact power
`(x+n*y mod 10,y)`. Its carry observer and the bounded reverse/add
arithmetic checks leave powered seed-196 construction open.

Production admission still requires a complete, compact
contextual action for the nonquiescent 196 cone under existing budgets.

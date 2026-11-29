# Carry-domain leaf reuse checkpoint

Status: **incomplete; the production HashLife cutover is not implemented**.

Frozen source:
`e7586f01a01659fbc703f4eedc54a1eb19ca8da5f64e141199e54ce00201fc6e`.
The earlier two-sided checkpoint and historical measurements remain unchanged.

## Retained changes

- Carry composition uses the exact reset law: `after ∘ before` is `before`
  when `after` is identity, otherwise `after`. It no longer evaluates both
  Boolean inputs to rediscover a known monoid member.
- Carry APIs reject noninteger numeric aliases and non-`CarryFn` operands.
  Exhaustive composition-order, associativity, identity and alias tests cover
  the change. A poisoned evaluator verifies composition executes no inputs.
- Direct and fused primitive leaf compilation now probe the same semantic
  `(kernel ID, signature ID, symbol)` binding before constructing functions.
  The existing adapter leaf store owns both this binding and the reverse
  interface admission. No executor, occurrence cache or tile arena was added.
- The key contains a bounded kernel literal, not a coordinate or producing
  action. The value is the complete local interface, including its output law.
  Equal carry exits alone are not used as output equivalence.
- Leaf reuse survives source-tile retirement. Cold binding reservations happen
  before kernel work, and local binding publication failures release their
  reservations. This does **not** establish transactional rollback across all
  semantic child arenas after a later construction failure.
- Independent inventory checks both directions of the leaf store, rejects
  orphan reverse admissions, and validates the admitted kernel/signature and
  full port declaration without executing semantic functions.
- Schema 6 forwards separate real leaf-product requests, early hits,
  evaluations, publications and late aliases. Source-interface bindings remain
  separately counted. Reporting remains read-only.

## Validation

The historical serial release run did not pass its powered-output absorption
gates or the five-minute limit. The new bounded contract and ownership checks,
Ruff, strict mypy and structural checks passed at the frozen source. A narrow
original-source radix control did not establish a powered radix cutover.

## Cold execution remains red

The frozen field probes disabled acceleration. Reverse/add failed its largest
sampled request within the watchdog and both families still used higher
temporal continuations. The bounded carry-leaf reuse result did not establish
the demanded public HashLife cutover.

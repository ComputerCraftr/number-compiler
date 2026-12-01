# Scheduler optimization and measurement

## How reuse works

If the same block of digits occurs twice, the compiler can reuse its
result when the operation and the boundary conditions also match. For
example, adding an incoming carry of 1 can turn a run of nines to zeros.
The same run with an incoming carry of 0 has a different result.

The shared [tile scheduler](../src/number_compiler/hashlife/execution/tile_scheduler.py)
stores checked results for matching source blocks and actions. Family arithmetic,
source admission, exact occurrences and demanded observations are distinct.
See [shared research](research/shared.md) for the algebra and
[release status](release-status.md) for current construction coverage.

## Publication contract

- Bind every image to its source, action, boundary, extent, radix and precision.
- Normalize arithmetic structure before interning it. Equal observations never
  authorize substitution of successor occurrences.
- Validate authority before using a warm cache. Reject stale, foreign or mutated
  handles; failed publication releases temporary reservations.
- Keep action interning, source discovery, admitted images and observers in
  separately accounted stores. Eviction may remove reuse, not correctness.
- Request output digits, physical clocks and optional classifiers independently.
  A width query must not render digits; streamed output must reuse construction.
- Count reflected coordinates as chart transport. In reverse/add, the
  physical carry travels from the units digit toward more significant digits.

Proofs for supplied actions do not establish cheap discovery of those actions.

## Measurements

Use [metrics schema 9](metrics.md#metrics-schema-9). Report construction, discovery, observation, rendering,
failed work, retained nodes and peak storage separately. A small final root,
large symbolic exponent or warm cache hit does not establish a construction bound.

The [causal tile growth runner](../devtools/benchmarks/causal_tile_growth_runner.py)
records requested, observed and missing samples under guarded execution.
Missing samples, refused construction and timeouts remain failures. Use the
[development guide](development.md#reproducible-release-commands) for
reproduction and release checks.

Measure warm and cache-bypassed queries separately from fresh installed CLI
processes. Include discovery and construction in cold cost. Use independent
bounded references at seams, growth boundaries and first failure; poison retired
executors and unrequested observers.

## Proof and release boundary

Each optimization needs a source/admission refinement and an applicable cost
argument. Associativity, supplied-word powering and projection identities alone
are insufficient. Keep the positive CLI and powered-construction assertions
active until they pass. Focused builds and cleanup do not replace the aggregate
Isabelle, full-unit, explicit P0 and installed-wheel checks described in
[development](development.md) and the [proof index](proofs.md).

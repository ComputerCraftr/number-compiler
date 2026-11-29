# Shared execution and proof ownership

Period: 2026-10-04 through 2026-10-10 (Sunday–Saturday).

[Week index](README.md)

## Objective

Consolidate shared arithmetic, HashLife and Isabelle ownership while preserving
family semantics, scheduler identity, budgets and release assertions.

## Changes

The registration reader follows ROOTS, rebases session paths to the proof root,
and validates dependencies across registrations. Shared arithmetic moved to
shared owners while recurrence-specific behavior remained in family adapters.
Proof sessions were grouped into shared, family and integration roots without
changing their theorem assumptions. The later proof inventory derives current
ownership from ROOT/ROOTS and parsed declarations.

Family adapters supply scheduler hooks explicitly. Shared payload audits check
issued snapshots, exact roots and child dependencies, with stale and foreign
handles rejected before reuse. Comma-specific ML conversion, profiling and
dependency-audit modules retain their family owner.

## Established results

Focused registration and ownership checks passed. Native dependency-aware
builds checked shared arithmetic and carry, reverse, Collatz and selected
Comma and Antihydra/Mahler components. Independent review compared mapped
proof declarations and retained their assumptions. These results did not
establish the separate global Comma or reverse family cutovers.

The baseline and migration validation had reverse construction and special
number release failures. Some Comma sessions exceeded the then-applicable
session limit, and an interrupted aggregate was incomplete. Those outcomes
were not counted as aggregate proof acceptance.

## Rejected approaches

A proof or runtime owner cannot be removed solely because its name appears
unused. Dependency analysis, family adapters and retained theorem assumptions
must establish the replacement and remaining callers.

## Validation provenance

The baseline was commit `d6fc72685aab9ed5c63701d46fcff7b2fbfa967d` in an
isolated acceptance worktree. Subsequent checks used a dirty development tree
and the resource limits in force at that time. They did not certify a clean
reviewed commit. Current policy and proof registration are maintained in the
[development guide](../../development.md) and [proof index](../../proofs.md).

## Remaining work

A clean source-bound acceptance run remained necessary after review. Existing
reverse, special-number and global Comma proof and production gates stayed open.

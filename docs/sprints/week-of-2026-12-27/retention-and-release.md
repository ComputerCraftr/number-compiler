# Retention and release evidence

Period: 2026-12-27 through 2027-01-02 (Sunday–Saturday).

[Week index](README.md)

## Objective

Keep release evidence and designated inputs while retiring only authenticated,
reproducible disposable payloads.

## Changes

## Retention identity and references

Source-copy retirement verifies the exact Git tree and recovery provenance
(`b98259aef`); interrupted runs and live leases are distinguished
(`df4ab4f7d`, `01df3d6a9`). Historical package and pip-copy retirement use
separate checked owners (`850350abf`, `2dd7d8bfe`). Completed replay evidence
can be compacted only inside its owned store after the associated checks
(`89193b59f`).

## Release input controls

The native capture checks compiler inputs (`423cae837`). Documentation was
reorganized into a task index and linked operational guides (`a656bfa27`).
The [retention guide](../../development-retention.md) owns the current commands;
the failed-build path now checks source pins, prior receipts and live use
without rebuilding or smoke-testing retired wheels (`3de8b8d5e`).

## Disposable output and historical evidence

The runner now drops confirmed empty logs and suppresses staging bytecode
(`13921e240`). Superseded private staging requires evidence of completed
package checks and a reference check (`29bdca97d`). The grouped review (`0e04f3fee`) distinguished inactive
environments from linked or reusable installations.

## Published source checks

The hosted source gate (`3e367e08c`) verified the push boundary and pinned
tooling. Installed-package qualification had a separate source identity.
See the [validation guide](../../development-validation.md) for current checks.

## Shared Python quality presets — 2026-12-28

Python configuration moved to shared strict presets in `76ed5eb2d`.

## Shared native quality checks — 2026-12-29

The shared LLVM 80-column profile replaced local Clang configuration in
`b693e9350`. Native checks covered translation units and headers separately.

## Established results

A historical retirement result is non-acceptance evidence. Preserve designated
wheels, source inputs, receipts, active leases and unknown references.

## Rejected approaches

A failed or nonreusable status alone does not establish that a process or a
child has stopped, and a historical artifact is not a current release seal.

## Validation provenance

The recovery comparison found different ZIP bytes after rebuilding a wheel.
Both artifact digests matter when tracing the original package and its rebuild.

## Remaining work

Crash recovery and release acceptance each require evidence for the exact
source under review.

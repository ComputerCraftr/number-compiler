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
package checks and a reference check (`29bdca97d`). The grouped environment
pass (`0e04f3fee`) removed six inactive environments containing 21,643
entries and accounting for 351,498,240 allocated bytes. Linked or reusable
environments remained protected.

## Published source checks

The [first hosted push](https://github.com/ComputerCraftr/number-compiler/actions/runs/52208821512)
checked the actual main range, pinned tooling checkout and scoped tests
(`3e367e08c`). The separate installed qualification for `69f0750db`
covered 405 focused checks and 18,736 aggregate tests. Hosted source
checks do not certify wheels or Isabelle sessions.

## Shared Python quality presets — 2026-12-28

The shared Python presets were integrated in `76ed5eb2d`; `39836fba1` was
then the qualified range tip. This records the Python configuration cutover,
not native preset parity: the C/C++ preset migration still needs its own
coverage and qualification.

## Shared native quality checks — 2026-12-29

The shared LLVM 80-column profile replaced the three local Clang
configuration files at `b693e9350`. The scoped receipt through
`f0b2cb5d7` binds Verified Tooling `49705fb46` to 49 translation units
and 82 headers across 271 jobs. It records 78 source, 95 scoped and 188
installed checks. Full release acceptance remains separate.

## Established results

A historical retirement result is non-acceptance evidence. Preserve designated
wheels, source inputs, receipts, active leases and unknown references.

## Rejected approaches

A failed or nonreusable status alone does not establish that a process or a
child has stopped, and a historical artifact is not a current release seal.

## Validation provenance

The scoped tooling gate for `3de8b8d5e` passed 123 tests with no skips.
The earlier recovery pilot removed both historical and staging wheels
(4,284,416 allocated bytes each). The replay records both digests because
the rebuilt ZIP bytes differed.

## Remaining work

Pending cleanup and any crash-recovery change require their own exact-source
qualification; this topic records no new release pass.

# Comma source-cycle release

The `comma` command reads a term on the unique infinite path starting at
20. The `comma-branches` command reads which next number the path takes
at a fork. The same release supplies A367620 and A400003.
[Rule, examples, and proof scope](../../docs/research/comma.md)

## Verify the release

Run the guarded check on a clean checkout.

```sh
python -m devtools.checks.release --comma-stage release
```

The gate checks the proof dependencies, compares the Isabelle exports to
the packaged data, and tests a fresh wheel. For current acceptance status
and the other release commands, see the
[release status](../../docs/release-status.md) and
[development guide](../../docs/development.md#reproducible-release-commands).

## Proof and packaged data

The registered release session checks the existence and uniqueness
of the source-20 stream and the exact writer used by the commands.
[Source-cycle session registration](../../proofs/isabelle/families/comma/source_cycle/ROOT) ·
[Source-cycle release theory](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy)

The wheel carries the checked [source-cycle data](../../src/number_compiler/kernels/comma_source_cycle_v4.json)
and [block directory](../../src/number_compiler/kernels/comma_source_cycle_v4.idx).
The separately checked [Entry receipt](../../src/number_compiler/kernels/comma_source_entry_v1.json)
supports decimal cuts measured from a certified wrap.
[Entry placement and signed cuts](../../docs/research/comma.md#decimal-digits-from-a-checked-cut)

## Earlier providers

The [forest deletion record](../../docs/sprints/week-of-2026-11-01/comma-global-cutover.md)
covers the retired finite forest and eager ranked provider.

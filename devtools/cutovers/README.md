# Comma source-cycle release

The public A367620 query uses the kernel-admitted source-cycle release. Its
registered authority is `Comma_Source_Cycle_Release`, theorem
`comma_source_cycle_release_checked`. Isabelle exports
`comma/source-cycle-v4.json`. The wheel contains
`kernels/comma_source_cycle_v4.json`. The registry binds the exact asset digest
to the theorem and its claims. The release carries the source cycle, checked
round recipes and source20 prefix program used for weighted cuts.

Run the guarded release gate on a clean checkout.

```sh
python -m devtools.checks.release --comma-stage release
```

The gate audits the proof dependencies, builds the registered native session,
compares its export with the packaged asset and tests a freshly installed wheel.
The installed checks verify exact values against independent references and
exercise fail-closed cases. The proof build uses the existing session timing
limits.

The finite public forest admission and the subsequent eager ranked provider
have been retired. Independent arithmetic and literal prefix comparisons remain.
The [forest deletion record](../../docs/sprints/week-of-2026-11-01/comma-global-cutover.md)
preserves the earlier migration history.

# Comma source-cycle release

The public `comma` and `comma-branches` queries use the kernel-admitted
source-cycle release. Their OEIS aliases are A367620 and A400003. Its
registered authority is `Comma_Source_Cycle_Release`, theorem
`comma_source_cycle_release_checked`. Isabelle exports
`comma/source-cycle-v4.json`. The wheel contains
`kernels/comma_source_cycle_v4.json`. The registry binds the exact asset digest
to the theorem and its claims. The release carries the source cycle, checked
round recipes and source20 prefix program used for weighted cuts.

The wheel also includes `kernels/comma_source_cycle_v4.idx`. Its fixed-width
directory binds the native export digest, exact block offsets, sizes, and
digests. It locates the prefix, cycle routing table, and round programs without
decoding the full export. The gate derives the directory from the actual
Isabelle bytes and compares it to the packaged index and its pinned digest.

The `Comma_Source_Entry_Release` session extends those checks to relative
decimal cuts at each certified phase wrap. It proves that the source-20
stream reaches the Entry and that guarded offsets follow the same physical
path. Its `comma/source-entry-v1.json` receipt carries the v4 digest and
the chart coordinates used by the five-block locator.
[Registered Entry theorem](../../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy)

The release gate also checks the `Comma_Packed_Entry_Band` child session.
Its signed carry and sparse-band laws use the existing Entry receipt.
[Registered packed-band theorem](../../proofs/isabelle/families/comma/source_cycle/writer/comma_packed_entry_band/Comma_Packed_Entry_Band.thy)

Run the guarded release gate on a clean checkout.

```sh
python -m devtools.checks.release --comma-stage release
```

The gate audits the proof dependencies, builds the registered native sessions,
compares both exports with the packaged assets and tests a freshly installed wheel.
The installed checks verify exact values against independent references and
exercise fail-closed cases. The proof build uses the existing session timing
limits.

The finite public forest admission and the subsequent eager ranked provider
have been retired. Independent arithmetic and literal prefix comparisons remain.
The [forest deletion record](../../docs/sprints/week-of-2026-11-01/comma-global-cutover.md)
preserves the earlier migration history.

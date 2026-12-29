# Comma commands

Choose a term index for the sequence, a compressed cut for an Entry window,
or a branch coordinate for fork choices.

[CLI reference](cli.md) · [Exit status](cli.md#exit-status) · [Budgets](cli.md#budgets-and-proof-scope)

- [Comma terms and forks](#comma-terms-and-forks)
- [Compressed Entry cuts](#compressed-entry-cuts)
- [Fork choices](#fork-choices)

## Comma terms and forks

<a id="a367620-global-provider-admission"></a>

`comma --nth N` and its case-insensitive A367620 alias count terms from 1
on the infinite decimal path beginning at 20. Both report `oeis_index`.
The named command reports `family=comma`. A367620 keeps the existing
`family=a367620` identifier and term options. It rejects `--seed`, `--base`, `--radix`, `--start` and `--events`.
Construction budgets are `--max-comma-states` (131,072) and `--max-comma-work`
(1,000,000); stricter resource limits still apply.

Value requests use the registered source-cycle v4 release artifact. The theorem
[`comma_source_cycle_release_checked`](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy)
checks the unique source-20 path, compiled writer and export contract. The
[Comma release gate](../devtools/cutovers/README.md) describes the artifact and
installed-wheel checks. Requests fail closed with
an `unresolved_sequence_boundary` error if the required admission or artifact
is unavailable or invalid. The following forms query the admitted sequence.

```sh
number-compiler comma --nth 1
number-compiler comma --nth 20000 --info temporal.clock
number-compiler a367620 --nth 412987860 --info safety.certificate --format json
number-compiler a367620 --nth 20000 --no-value --info safety.certificate --info metrics --format json
```

The safety.certificate packet distinguishes `runtime_verified` from
`isabelle_instance_checked`. Only an exact artifact registered against the
global kernel release contract can authorize values; metadata or a checksum
alone cannot. `--info metrics` alone never initiates certificate verification
or arithmetic. Metrics remain read-only schema 9.
The `comma` metrics lane reports indexed reads, decoded blocks and writer
work when the source owner publishes those measurements. The lane is omitted
until the owner supplies counters. [Comma mathematics](research/comma.md)

Set `NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX=1` to request the guarded
weighted clock from the first selected northern child at index `412987860`.
When admitted, it uses the source-cycle graph and normalized sector actions
to locate the cut and its surrounding fork. The clock packet and its value
use the same source receipt. Queries before that boundary and requests outside
the guarded resource scope retain the existing exact path or refusal.
With the setting unset, literal queries can build the prepared CRT clock
starting at the first query after the checked fork, index `143710993553`.
An existing source owner can reuse the clock for value, clock, and relative
Entry queries. Set `0` to disable optional literal acceleration. Compressed
index grammars use the same prepared clock under their own resource limits.

### Compressed Entry cuts

`--entry-cut WRAPS,OFFSET` selects the term at an offset from the checked
Entry at exponent `929 + 924*WRAPS`. Wrap zero selects the first such Entry.
The four-component form `WRAPS,COEFFICIENT,EXPONENT,COLLAR` gives the exact
offset `COEFFICIENT*10^EXPONENT + COLLAR` with a signed collar. The coefficient
and collar magnitudes fit 128 bits. The wrap count and offset exponent fit
4,096 bits, subject to the supplied `--max-index-bits` limit on the transmitted
coordinates.

```sh
number-compiler comma --entry-cut 1,7,900,-41 --entry-band 893,16 --info metrics --format json
```

The band uses units-first decimal positions. A JSON response retains the
compressed Entry address as its index. Omit the band to render a feasible full
decimal result under the output cap. The source owner checks the Entry phase,
offset, and headroom against the checked Entry receipt. It authenticates the
five demanded round blocks without folding the absolute elapsed clock.
When the guarded weighted clock is issued, an absolute origin for the Entry
is projected from that same clock and its ordered return advances the exponent
by 924.
An address that crosses into the germ reports
`unknown` and exits 3. The regular `--nth` selector continues to accept
ordinary absolute indices and their exact fallbacks.
[Checked Entry result](../proofs/isabelle/families/comma/source_cycle/release/comma_source_entry_release/Comma_Source_Entry_Release.thy)

For a supported sparse Entry, the source packs its two bounded edges once.
The signed carry determines the intervening zero or nine span. Subsequent
cuts through the same source use that action directly, including across a
seam. The band, point, stream and decimal render use the same source lease.

On a wheel built with `NUMBER_COMPILER_BUILD_NATIVE_COMMA=1`,
`NUMBER_COMPILER_ENABLE_NATIVE_COMMA=1` selects the native decimal tile
receiver. Eligible mixed words and seams use packed SIMD on x86-64 and ARM64.
Homogeneous zero or nine runs can be emitted directly. An admitted mixed
word serves digit, band, stream and render demands through the same
revocable source lease. Existing work and state limits apply to both native
and scalar receivers.

### Fork choices

`comma-branches --nth N` and its case-insensitive A400003 alias count
only forks, starting at 1. Both report `comma_fork_index`. At a fork, the two possible next terms have a
smaller and a larger child. The choice that continues along the proved path
is encoded as 0 for the smaller child and 1 for the larger child. Fork 1
chooses 0, and the choices repeat every 314 forks. The decoder uses the
checked entry and ordered cycle in the same source-cycle export. A branch
request does not compute the corresponding term or replay earlier forks.

```sh
number-compiler comma-branches --nth 1
number-compiler A400003 --nth 3 --format json
number-compiler comma-branches --nth-power10 100 --info metrics
```

The branch commands accept `--info metrics` and `--info safety.certificate`.
They use the same Comma state and work limits as term requests. With
`--no-value`, the certificate reports the registered proof and leaves
`runtime_verified` false. A value request verifies the demanded cycle block.

A400003 is the current OEIS identifier. The older identifier A399179 occurs
in historical records. The branch coordinate leaves the established A367620
term numbering intact, including the difference at the first fork.
[OEIS renumbering notice](https://oeis.org/wiki/Deleted_sequences) · [First-fork term indices](research/comma.md#first-fork-index-discrepancy)

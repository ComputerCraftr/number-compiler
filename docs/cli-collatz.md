# Collatz commands

Use the physical clock for individual steps. The accumulator instead counts
completed normalized successors. Check the selected clock before comparing outputs.

[CLI reference](cli.md) · [Exit status](cli.md#exit-status) · [Budgets](cli.md#budgets-and-proof-scope)

- [Collatz diagonal carry observations](#collatz-diagonal-carry-observations)
- [More Collatz observations](#more-collatz-observations)
- [Collatz accumulator action](#collatz-accumulator-action)
- [Collatz guarded innovation observations](#collatz-guarded-innovation-observations)
- [Collatz finite execution safety](#collatz-finite-execution-safety)

## Collatz diagonal carry observations

A carry moves a value from one digit column into the next. For example,
adding 8 and 7 leaves 5 in the units column and passes 1 to the tens
column. `--info temporal.diagonal-carry` reads the carry summary for the
requested Collatz prefix.
It reports normalized and physical endpoints separately, including a pending
odd half-step. `--temporal-clock-max-digits` bounds its binary spatial field;
truncated fields are marked incomplete. The packet also reports the aggregate
two-ledger Laurent defect when it fits that bound. This aggregate is not a sum
of historical per-step carry polynomials. A moving-cut reflection is sparse,
including negative exponents, and never pads a word to the temporal index.

Ordinary values, metrics and temporal summaries do not construct these fields.
The finite source-window executor shares its admitted action with endpoint,
clock and demanded innovation consumers; it does not infer an unrestricted
future parity word or a periodic orbit.

```sh
number-compiler collatz --seed 27 --nth 64 --no-value --info temporal.diagonal-carry --temporal-clock-max-digits 256 --format json
```

`--info temporal.carry-bellman` finds the first positive offset at which the
homogeneous ×3, ×5 and ×15 carries on the centered source `x + 1` are
simultaneously even at all requested binary cuts.
`--temporal-bellman-cuts` accepts comma-separated cut positions.
`--temporal-bellman-horizon` counts normalized odd steps from the selected
endpoint. The source must force the entire odd interval from a completed
normalized step. The packet reports the corresponding physical horizon and
first physical offset, using two physical ticks per odd step.
The `corrected` field applies the moving correction `−2^t` to the ×3
lane and reports the first aligned event with the ×5 and ×15 lanes.
It also reports the low bits of the scaled physical numerator
`3^t (x + 1) − 2^t` at the requested horizon. Both event results share
the same source and cuts.

```sh
number-compiler collatz --seed 7 --nth 2 --no-value --info temporal.carry-bellman --temporal-bellman-cuts 2,3 --temporal-bellman-horizon 2 --format json
```

`--info temporal.carry-hermite` asks for one weighted carry coefficient at
an admitted odd Collatz endpoint. The comma-separated
`--temporal-hermite-demands` gives alternating port and binary cut numbers.
Ports 0 through 3 are the corrected ×3 and homogeneous ×3, ×5 and ×15
carries. Port 4 selects the staged wrap, and ports 5 through 7 select the
corresponding output bits. `--temporal-hermite-start`,
`--temporal-hermite-stride-log`, and `--temporal-hermite-levels` describe
exponents `start + 2^stride_log * q`, for `0 <= q < 2^levels`.
`--temporal-hermite-order` selects the binomial weight and
`--temporal-hermite-sigma` accepts 1 or -1. The entire section needs an
issued all-odd future and a complete, canonical Cartier section. Invalid or
unadmitted requests fail rather than extending the physical trajectory.

```sh
number-compiler collatz --seed 340282366920938463463374607431768211455 --nth 0 --no-value --info temporal.carry-hermite --temporal-hermite-demands 1,134,2,134 --temporal-hermite-start 4 --temporal-hermite-stride-log 4 --temporal-hermite-levels 1 --temporal-hermite-order 2 --format json
```

## More Collatz observations

### Collatz accumulator action

`collatz --info temporal.accumulator --temporal-accumulator-modulus M` requests the residue of the original
source plus its completed **normalized** successors. An odd normalized step
includes its forced division; it consumes two physical ticks. An unmatched
final odd physical tick is reported by the pending phase and is not added as
a normalized successor. The selected `--nth` index remains physical time.
The modulus defaults to 257. This observer uses the same admitted root image
as a requested value and is not constructed for ordinary value/clock queries.

```bash
number-compiler collatz --seed 27 --nth 16 --no-value --info temporal.accumulator --temporal-accumulator-modulus 49 --format json
```

Joint affine coefficients are budgeted even when only a modular output is
requested. This does not promise cheap arbitrary-horizon accumulator queries
or use a bounded Moore observation class as an endpoint cache key.

### Collatz guarded innovation observations

`collatz --info temporal.macro` reports the first guarded boundary macro
actually executed by the source-image constructor. `--info temporal.innovation-borrow`
requests the signed normalized second-innovation tape for the requested prefix at an odd
modulus between 3 and 4096 (default 257). It also reports bounded radix-6 and
radix-10 position spectra when the admitted return supports them. These
spectra describe certified return sources, not a prediction of an unknown
parity itinerary. Both may accompany a value request.

```bash
number-compiler collatz --seed 2174 --nth 13 --no-value --info temporal.innovation-borrow --temporal-innovation-borrow-modulus 49 --format json
```

The tape is selected from the authenticated run grammar, including admitted
mixed-word repetitions and exact cycles. Its finite input-driven Moore machine
keeps both possible next parity inputs; the arithmetic producer supplies the
actual input. Signed, borrow-punctured and carry-punctured machines are separate
observation quotients. They do not establish an autonomous finite quotient of
all future Collatz branches. Physical ticks, completed normalized steps and a
pending odd half-step remain separate.
These information requests do not demand the whole chronological accumulator;
add `--info temporal.accumulator` when that output is needed. Ordinary value requests
do not construct the modular Moore observer.

Finite-horizon Moore IDs authorize reuse of the declared output word only at
that horizon. They do not identify endpoint or width actions. Guarded arithmetic
macros separately authenticate their source cylinder and physical duration.

The `6305R` packet distinguishes macro-wide `physical_ticks` and
`normalized_symbols` from `return_physical_ticks` and
`return_normalized_steps`. The latter arrays exclude entry and exit transfers:
a return with zero tail `j` consumes `j+4` physical ticks and `j+2` normalized
steps. Guarded `0563` and `26847` actions likewise include the final division
needed to complete their normalized boundary. Shorter requests retain their
exact physical endpoint instead of rounding up to a macro boundary.

## Collatz finite execution safety

Collatz `safety.execution` asks whether any event in the admitted finite prefix fell
strictly below the starting seed. Its exact affine endpoint, Hensel cylinder
and normalized inverse-threshold envelope are included. Events stop at one,
as for the other event observations. A false result only describes this
prefix; it is not a claim about the infinite trajectory. Safety reuses event
discovery, but its demanded threshold construction still costs work.

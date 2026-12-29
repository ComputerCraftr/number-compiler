# Antihydra commands

Choose an arithmetic index for a value or a physical clock for tape observations.
The finite exclusion and ledger queries each use their own bounds.

[CLI reference](cli.md) · [Exit status](cli.md#exit-status) · [Budgets](cli.md#budgets-and-proof-scope)

- [Antihydra arithmetic and physical observations](#antihydra-arithmetic-and-physical-observations)
- [Arithmetic values](#arithmetic-values)
- [Raw powers of fifteen](#raw-powers-of-fifteen)
- [Checking a finite exclusion](#checking-a-finite-exclusion)
- [Counting finite survivors](#counting-finite-survivors)
- [Finite seeds and binary carry ports](#finite-seeds-and-binary-carry-ports)
- [Physical receipt](#physical-receipt)
- [Carry fields](#carry-fields)
- [Physical clocks](#physical-clocks)
- [Antihydra finite safety and ledger](#antihydra-finite-safety-and-ledger)

## Antihydra arithmetic and physical observations

The literal machine reads one tape cell, may overwrite it, and moves the
head one cell per step. A physical return is when it reaches the next
designated tape section. Use the arithmetic value for the number sequence
and the physical observations for the head, tape, and moves.

### Arithmetic values

The ordinary value is the total arithmetic state `H`. For example,
`number-compiler antihydra --nth 0` prints `8`, and `--nth 1`, `--nth 2`
and `--nth 3` print `12`, `18` and `27`. Each update is `floor(3H/2)`.
The index is zero-based and agrees with `A386792`. The JSON index unit
`macro_returns_after_startup` names this arithmetic index.
A physical return at that index requires a live machine and a safe ledger
through the requested prefix. [Arithmetic and ledger theorems](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Family_Iteration.thy)

At the end of the eleven-step blank-tape startup, the left mark run is
empty and the right run has length four. At a live two-run section with
right-run length `b`, the arithmetic coordinate is `H = b + 4`.
The excess over startup `x = H - 8` starts at zero and updates by
`floor(3x/2) + 4`. The Mahler coordinate `D = H - 1` starts at seven and
updates by `floor((3D + 1)/2)`. [Startup and section encoding](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Macro_Grammar.thy)

The ledger starts at zero, adds 2 on even `H`, and subtracts 1 on odd
`H`. The arithmetic sequence continues through a negative ledger.
`safety.ledger` and `arithmetic.modular` use the arithmetic owner without a
physical clock roof.

[Arithmetic contract](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Arithmetic_Release.thy)

### Raw powers of fifteen

```sh
number-compiler antihydra --nth 7 --no-value --info arithmetic.raw-suffix --suffix-width 7 --suffix-split 3 --format json
```

This reads the last seven decimal digits of 15⁷, including the leading
zero in `0859375`. The split counts three digits from the right. Multiplying
375 by 15 sends carry 5 across the split. The entire suffix sends carry
1 to the left and becomes `2890625`. The two matrices for each string
append the digit-plus-one factors from left to right, modulo 5 and 25.
These are raw powers. The physical Antihydra correction and ledger have
separate observations.

Use a width from 7 to 128 (default 7), an interior split (default 1)
and an exponent at least the width with at most 4,096 bits.
`--max-observer-terms` bounds phase arithmetic and digit folds.
Use `--no-value` to avoid requesting the ordinary term.

### Checking a finite exclusion

```sh
number-compiler antihydra --nth 46 --seed-bits 32 --exit-limit 76 --no-value --info safety.seed-exclusion --format json
```

Check when each surviving positive seed below 2³² first loses its last
possible fractional input. Here 11,906 survive depth 46. The last failure
is at 76 for seed 3,097,089,134. With a limit of 75 at least one remains
unresolved. The first and last exits describe the survivors only.
Ties for the last observed exit select the smallest seed. If no survivor exits,
the packet omits the exit depths and seed. The upper endpoint is excluded.

For example, with `--nth 3 --seed-bits 3 --exit-limit 7`, four of seven
positive seeds survive depth 3. By tick 7, five have been excluded and
two remain undecided. The last observed exit was at tick 6.
The request now exits 3 with `status: unknown` and `completion: incomplete`.
An undecided seed has no safety guarantee. Other completed observations in
the same request remain available. Text mode sends the same information
fields to stderr.

The fields `total_positive_seeds`, `initial_depth_survivors` (also
`positive_count`), `excluded_through_horizon`, `undecided` (also
`unresolved`) and `continuation_horizon` distinguish the two stages.
When a survivor exits, `last_observed_exit` records the latest such tick.
Only complete exclusion with an observed exit supplies
`certified_worst_case_exit` and its compatibility field `last_exit`.
For the seven-seed example, tick 12 completes exclusion and returns exit 0.

Use 1–56 seed bits, an admission depth from that bit count to 90, and
an exit limit between the depth and 190 (default 190). Work and storage
limits can refuse the request before enumeration finishes. A refusal
does not establish exclusion. The native path streams left words against
packed right records. For long continuations it can check eight ticks
at once. A rejected block is checked one tick at a time from its inlet
to identify the first failure. Native results count table construction
steps (`atlas_setup`), lookups (`atlas_probes`), accepted blocks
(`atlas_jumps`) and individual ticks (`scalar_steps`). Each accepted
block advances eight ticks for one lookup. Python uses the sorted list and independently
checks the finite guards. Neither result classifies the blank machine.

For sparse windows the native solver groups possible endings before
constructing right records. For example, at `--seed-bits 28 --nth 46`
it joins two 20-tick prefixes with six remaining ticks. It checks the
exact circular interval and fractional cutoff for each candidate.
The requested depth stays 46. The flat scan remains available for
dense windows and when the directory would exceed the storage budget.

Native `split` gives the left prefix length. In the sparse case,
`right_prefixes` counts shorter inputs, `right_words` counts reconstructed
records, and `occupied_buckets` counts nonempty groups. The solver inspects
`bucket_inspections` entries, including those outside the exact window.
Only entries inside it count toward `raw_hits`. The reserved arrays in
`bucket_scratch_bytes` already include the live records in `packed_bytes`.
For larger sparse jobs the solver tracks how many leading digits still
match the greedy boundary. It looks up the corresponding fractional
limit and its rank. The `kneading_setup` field counts the charged
boundary and rank preparation steps, with zero for a direct walk.
These counts depend on the split. Compare survivor and exit results at
the same seed bound, depth and limit.

### Counting finite survivors

```sh
number-compiler antihydra --nth 46 --no-value --info safety.seed-count --seed-bits 32 --format json
```

This counts 11,906 positive seeds below 2³² with a nonempty fractional
interval after 46 steps. The four-quarter merge keeps a moving window
and its wrap prefix. It charges setup, keys, a push, pop and splice for
each possible pair, and each window test against `--max-observer-terms`.
The heap counters report actual operations within that reservation.
Insufficient work or storage causes refusal. A positive count says
nothing about the existence of an infinite continuation.
When the four-quarter setup exceeds the work budget, a supported sparse
join counts accepted pairs without collecting or sorting seeds. Use
`safety.seed-range` for the sorted list.

### Finite seeds and binary carry ports

```sh
number-compiler antihydra --nth 3 --no-value --info safety.seed-range --seed-bits 3 --format json
number-compiler antihydra --nth 9 --no-value --info arithmetic.borrow-span --borrow-cut 9 --borrow-width 3 --format json
```

The first command finds the positive centered seeds below eight that admit
some fractional part staying strictly below one half through three steps.
It returns 1, 4, 5 and 6. Use `1 <= seed-bits <= nth <= 4096`.
The split index charges setup branches and search visits against
`--max-observer-terms` and each returned seed against `--max-output-bits`
at the declared width. When building and searching the two full banks risks exceeding the work budget,
a sparse join can reuse one shorter prefix bank on both sides. It rotates
a mask of allowed suffixes, checks both neighboring buckets including wrap,
then checks each candidate against the exact integer and fractional bounds.
The work limit counts source branches, attempted joins, bucket records,
suffix tests, mask probes and inspected pairs. To request a larger list,
set an explicit output allowance. For example, 44-bit seeds at depth 66
require 6,869,940 output bits. The default output budget refuses this list.

For one specified fractional tail, use the
`finite-safety` detail of `safety.ledger`.

The second command subtracts the floor correction from the raw product
at binary positions 9 through 11. It returns chunk 3 with incoming borrow
0 and outgoing borrow 1, plus the low three bits of each product carry at
both cuts. Positions count from zero in the scaled value `10^n H_n`.
The request requires a safe ledger prefix, at most 4096 returns and
`borrow-cut + 2 * borrow-width <= 4096`. See the
[finite window and carry examples](research/antihydra-mahler.md#joining-two-finite-windows).

### Physical receipt

The physical receipt covers the third live return from blank tape.

```sh
number-compiler antihydra --nth 3 --no-value --info safety.certificate --format json
```

The result has `H=27` and ledger 6 at state E reading a blank. The
head is at cell 17, and the marked cells are the inclusive ranges
`[-13,-8]` and `[-6,16]`. Coordinates measure distance from the initial
head, with right positive. The clock records 201 left moves and 218
right moves, for 419 physical ticks including startup.

Use `--physical-certificate PATH` with the same observation to verify a
copy of the receipt. It must match the requested index and checked
release, including its machine and proof identity. A changed file exits
with code 2. An index with no packaged receipt reports `unknown` and
exits with code 3. The receipt concerns one finite live execution.
[Physical release theory](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Release.thy)

### Carry fields

`--info temporal.diagonal-carry` projects the raw multiplication and corrected
physical carry fields from that same authenticated arithmetic endpoint.
`--spatial-width 0` requests every significant column; a positive width requests
a bounded prefix. `--max-observer-terms` and the query's resource budget apply
before field allocation. The packet carries eleven lanes in 32-bit column slots,
with explicit lane offsets and widths; large packed words use the common exact
hexadecimal integer encoding. It does not retain intermediate temporal rows.

The raw floor of `(3/2)^n * a(0)` differs from iterating the physical integer
floor. The returned correction keeps them distinct. Its scope is the
requested arithmetic value.
Ordinary value, ledger and temporal-summary requests do not construct the field.

### Physical clocks

If a request crosses a discovered halt, the physical observations report an
unavailable result with the actual halt boundary. The halt records the state,
head, tape, and move counts at the first undefined transition.
[Blank-run refinement](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Return_Refinement.thy)

The clock reports physical moves, including startup. Request it alongside
the arithmetic value to see both coordinates. The compatibility Python
entry points `run()` and `CylinderEngine.execute()` use the same physical
semantics.
[Clock theorem](../proofs/isabelle/families/antihydra/antihydra/Antihydra_Physical_Cylinder.thy) ·
[Physical machine and arithmetic scope](research/antihydra-mahler.md)

## Antihydra finite safety and ledger

Ask the ledger view for the balance, its lowest point, and the first
negative return in the requested prefix. The finite safety view checks
the fractional part of a supplied real tail over that prefix.
The finite safety and graph views use the same fractional tail and count
physical ticks. The graph view covers the certified 60/40 row and its
rotation, up to 2,048 copies.
[How finite checks relate to the conditional halt theorem](research/antihydra-mahler.md#a-conditional-result-for-z-safe-orbits)

Set `NUMBER_COMPILER_ENABLE_MAHLER_DIGIT_REFUSAL=1` to try the bounded
digit check for a refusal on the first or second tick. An admitted first
tick still uses the exact source action.

For example, at index 2 the centered integer is 17. With a supplied
fraction of `53/108`, a two-tick finite safety request reaches integer 39
and fraction `17/48`. The integer source and the fraction independently
select the two-tick return. The verifier checks the intermediate cuts and
the receiving odd guard. The result describes only the supplied finite
tail. [Checked odd-return equations](../proofs/isabelle/integration/antihydra_mahler/return_algebra/Mahler_Odd_Return_Algebra.thy)

```sh
number-compiler antihydra --nth 254 --no-value --format json \
  --info safety.ledger --safety-ledger-detail finite-safety --safety-horizon 4 \
  --info temporal.macro --temporal-macro-kind graph-action --temporal-macro-copies 2 \
  --fractional-tail 1/57
```

The explicit `graph-path` kind reports the selected decimal edge and a
finite safety result for the same fractional source. An admitted one-copy
request uses the ordered two-tick action. Longer or unadmitted requests use
the existing finite safety evaluator. The reported edge describes the first
physical tick and grants finite-path authority.

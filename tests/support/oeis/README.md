# External OEIS test fixtures

The On-Line Encyclopedia of Integer Sequences (OEIS) supplied these data. The
fixtures are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
as stated in the [OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement).
They are independent offline test references. They do not supply runtime lookup
data or proof authority and are excluded from the wheel.

## Finite extracts

Retrieved on 2026-11-29 except for the rows identified below. Each
extract retains only the listed data rows from the linked b-file. Original
indices and values are preserved, with whitespace normalized as needed and
source comments omitted. The local loader verifies the extracted bytes
against [SHA256SUMS](SHA256SUMS).

| OEIS entry | Source b-file | Original first index | Retained indices | Test interpretation |
| --- | --- | ---: | --- | --- |
| [A000040](https://oeis.org/A000040) | [b000040.txt](https://oeis.org/A000040/b000040.txt) | 1 | 1–100 | One-based prime rank. Selection starting at 2 uses rank minus one. |
| [A000720](https://oeis.org/A000720) | [b000720.txt](https://oeis.org/A000720/b000720.txt) | 1 | 1–100, 1,000, 10,000, 100,000 | Prime count through the inclusive cut. |
| [A000225](https://oeis.org/A000225) | [b000225.txt](https://oeis.org/A000225/b000225.txt) | 0 | 0–31 | Mersenne values by exponent. The production source starts at exponent 1. |
| [A000351](https://oeis.org/A000351) | [b000351.txt](https://oeis.org/A000351/b000351.txt) | 0 | 0–40 | Source powers `5^n` for the raw-value route and the independent continuant and cylinder oracles. |
| [A000043](https://oeis.org/A000043) | [b000043.txt](https://oeis.org/A000043/b000043.txt) | 1 | 1–8 | Positive Mersenne-prime exponents by rank. |
| [A000668](https://oeis.org/A000668) | [b000668.txt](https://oeis.org/A000668/b000668.txt) | 1 | 1–8 | Positive Mersenne-prime values at the corresponding ranks. |
| [A000215](https://oeis.org/A000215) | [b000215.txt](https://oeis.org/A000215/b000215.txt) | 0 | 0–8 | Fermat values by index. |
| [A006577](https://oeis.org/A006577) | [b006577.txt](https://oeis.org/A006577/b006577.txt) | 1 | 1–64 | Ordinary Collatz ticks from the seed through its first 1. An accelerated odd step takes one tick plus the number of ensuing halvings. |
| [A008884](https://oeis.org/A008884) | [b008884.txt](https://oeis.org/A008884/b008884.txt) | 0 | 0–111 | Ordinary seed-27 Collatz orbit through its first 1. |
| [A006960](https://oeis.org/A006960) | [b006960.txt](https://oeis.org/A006960/b006960.txt) | 0 | 0–20 | Ordinary decimal reverse/add from seed 196, including the seed at tick zero. |
| [A036447](https://oeis.org/A036447) | [b036447.txt](https://oeis.org/A036447/b036447.txt) | 0 | 0–16 | Seed 1, double then reverse decimal digits. Live `2rev10` tick `n + 1` equals `2 * a(n)`. |
| [A045539](https://oeis.org/A045539) | [b045539.txt](https://oeis.org/A045539/b045539.txt) | 0 | 0–16 | Seed 1, multiply by five then reverse decimal digits. Live `5rev10` tick `n + 1` equals `5 * a(n)`. |
| [A065318](https://oeis.org/A065318) | [b065318.txt](https://oeis.org/A065318/b065318.txt) | 1 | 1–8 | Decimal seeds whose first palindrome occurs after exactly 24 reverse/add ticks. The row index orders the seeds. |
| [A400003](https://oeis.org/A400003) | [b400003.txt](https://oeis.org/A400003/b400003.txt) | 1 | 1–314 | One-based fork choices of the infinite decimal comma path from 20, where 0 selects the smaller child. |
| [A386792](https://oeis.org/A386792) | [b386792.txt](https://oeis.org/A386792/b386792.txt) | 0 | 0–32 | Antihydra arithmetic state `a` from 8, indexed by arithmetic returns. |

The extracts retrieved on 2026-11-30 are A000351 (b-file by T. D. Noe),
A036447 (Harvey P. Dale), A045539 (Alois P. Heinz), A065318
(Vincenzo Librandi), and A400003 (Paul G. Roberts). The A400003 table was
previously published as A399179 and retains its original one-based indices. The A006960 b-file credits T. D. Noe and Michael Lee.

The Mersenne-prime extracts give positive controls only. The Fermat values give
arithmetic controls only. The Antihydra extract supplies no tape or ledger data.

## Sequence and projection coverage

The [CLI capability inventory](../../../docs/cli.md#output-and-observations)
lists the registered families and observation views. These are the independent
reference paths for their mathematical outputs.

The [OEIS command catalog](../../../docs/cli.md#oeis-commands) lists the exact
projections published by the installed CLI and explains which references need
a different source or query contract. The test extracts remain outside that
runtime path.

| Family or projection | Published reference | Literal and specialized coverage |
| --- | --- | --- |
| `reverse-add` endpoint, digits, palindrome search | A006960 decimal orbit, A065318 decimal first-hit seeds | Seeded digit formulas in bases 2, 3, 5, 10 and 16, binary and ternary powered owners and residues, decimal residue, carry and source-clock checks. A006960 supplies a finite orbit prefix. |
| `2rev10` endpoint and digits, `5rev10` endpoint and digits | A036447 and A045539, shifted and scaled after a separate seed tick | Other seeds, including zero and sources with trailing zeros, use literal decimal recurrence. Existing tests cover `2rev10` palindrome search and the residue, carry, digit-field, ordered-matrix and closed endpoints. |
| Binary ×5 reversal arithmetic | Literal comparison | The generic radix reversal and multiply formula compose against a binary string oracle. The CLI registry exposes `5rev10`. |
| Collatz physical ticks, accelerated events and radix projections | A008884 orbit and A006577 first-1 ticks | Literal parity and halving oracles check event words, arithmetic and transport. Radix 2, 3 and multiples of 6 are views of the same ordinary trajectory. |
| Antihydra arithmetic, tape, safety and Mahler CF | A386792 arithmetic returns, A000351 CF source powers | Tape, clock and guarded arithmetic retain literal checks. CF tests cut significant `5^n` digits for the cylinder, equivalent moving windows of `5^n` and `2^(-n)`, and zero-filled fixed-cut residues. The digit-to-coefficient map adds one at every position. [Separate cylinder boundary tests](../../sequences/antihydra/test_mahler_cf_cylinder.py) cover the 539/540 boundary. |
| Comma `comma`, gap and first-stop projections | A367620 for one-based terms | Literal fork, gap and stop oracles exercise the other projections and certificate checks. |
| Comma `comma-branches` | A400003 for one-based fork decisions | The published 314-row table tests one period and independent periodic controls test the wrap. |
| Prime selection and inclusive rank | A000040 and A000720 | Existing source and wheel tests cover shifted starts, coordinates, rank and prefix consumers. |
| Fermat and Mersenne endpoint, primality, factor and root views | A000215, A000225, A000043 and A000668 | Existing exact formula and certificate tests cover the other number-theory outputs. |

## A367620

The [local fixture](b367620.txt) is an unmodified copy retrieved on 2026-09-23.
See the [OEIS A367620 entry](https://oeis.org/A367620) and the
[source b-file](https://oeis.org/A367620/b367620.txt).

- Original offset: 1. Rows: 1–20,000; first value 20; last value 1,039,404.
- SHA-256: `6b905a1bd72888bfef1bbea65d75c286a0a07e5652f3365a6bddd4a1f1011a5b`.
- The separately published first-fork index is disputed by the independent
  literal counter; no disputed anchor was inserted into this table.

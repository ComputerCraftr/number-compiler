# External OEIS test fixtures

The On-Line Encyclopedia of Integer Sequences (OEIS) supplied these data. The
fixtures are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
as stated in the [OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement).
They are independent offline test references. They do not supply runtime lookup
data or proof authority and are excluded from the wheel.

## Finite extracts

Retrieved on 2026-11-29. Each extract retains only the listed data rows from
the linked b-file. Original indices and values are preserved, with whitespace
normalized as needed and source comments omitted. The local loader verifies
the extracted bytes against [SHA256SUMS](SHA256SUMS).

| OEIS entry | Source b-file | Original first index | Retained indices | Test interpretation |
| --- | --- | ---: | --- | --- |
| [A000040](https://oeis.org/A000040) | [b000040.txt](https://oeis.org/A000040/b000040.txt) | 1 | 1–100 | One-based prime rank. Selection starting at 2 uses rank minus one. |
| [A000720](https://oeis.org/A000720) | [b000720.txt](https://oeis.org/A000720/b000720.txt) | 1 | 1–100, 1,000, 10,000, 100,000 | Prime count through the inclusive cut. |
| [A000225](https://oeis.org/A000225) | [b000225.txt](https://oeis.org/A000225/b000225.txt) | 0 | 0–31 | Mersenne values by exponent. The production source starts at exponent 1. |
| [A000043](https://oeis.org/A000043) | [b000043.txt](https://oeis.org/A000043/b000043.txt) | 1 | 1–8 | Positive Mersenne-prime exponents by rank. |
| [A000668](https://oeis.org/A000668) | [b000668.txt](https://oeis.org/A000668/b000668.txt) | 1 | 1–8 | Positive Mersenne-prime values at the corresponding ranks. |
| [A000215](https://oeis.org/A000215) | [b000215.txt](https://oeis.org/A000215/b000215.txt) | 0 | 0–8 | Fermat values by index. |
| [A006577](https://oeis.org/A006577) | [b006577.txt](https://oeis.org/A006577/b006577.txt) | 1 | 1–64 | Ordinary Collatz ticks from the seed through its first 1. An accelerated odd step takes one tick plus the number of ensuing halvings. |
| [A008884](https://oeis.org/A008884) | [b008884.txt](https://oeis.org/A008884/b008884.txt) | 0 | 0–111 | Ordinary seed-27 Collatz orbit through its first 1. |
| [A006960](https://oeis.org/A006960) | [b006960.txt](https://oeis.org/A006960/b006960.txt) | 0 | 0–20 | Ordinary decimal reverse/add from seed 196, including the seed at tick zero. |
| [A386792](https://oeis.org/A386792) | [b386792.txt](https://oeis.org/A386792/b386792.txt) | 0 | 0–32 | Antihydra arithmetic state `a` from 8, indexed by arithmetic returns. |

The Mersenne-prime extracts give positive controls only. The Fermat values give
arithmetic controls only. The Antihydra extract supplies no tape or ledger data.

## A367620

`b367620.txt` is an unmodified copy retrieved on 2026-09-23.
See the [OEIS A367620 entry](https://oeis.org/A367620) and the
[source b-file](https://oeis.org/A367620/b367620.txt).

- Original offset: 1. Rows: 1–20,000; first value 20; last value 1,039,404.
- SHA-256: `6b905a1bd72888bfef1bbea65d75c286a0a07e5652f3365a6bddd4a1f1011a5b`.
- The separately published first-fork index is disputed by the independent
  literal counter; no disputed anchor was inserted into this table.

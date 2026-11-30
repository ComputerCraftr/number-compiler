# Number Compiler

Number Compiler computes exact sequence terms, digits, and other requested
properties. It supports reverse/add, `2rev10`, `5rev10`, Collatz, Antihydra,
primes, Fermat and Mersenne numbers, and the A367620 Comma sequence.

## Quickstart

From the repository root, with a Python 3.11 or newer virtual environment
active, install the package and try a few terms:

```sh
python -m pip install -e .
number-compiler --list-families
number-compiler 2rev10 --seed 120 --nth 1
number-compiler 5rev10 --seed 120 --nth 1
number-compiler a367620 --nth 1
```

The last three commands print `42`, `105`, and `20`. The two reversal
operations read the decimal digits backwards and multiply by 2 or 5.
The Comma source-cycle proof establishes the unique infinite stream from 20,
and the release binds its writer to a checked certificate.
[Release theorem](proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy) · [Release gate](devtools/cutovers/README.md)

## Where to read next

- [Current research findings and reading guides](docs/index.md#current-findings)
- [CLI and typed Python API](docs/cli.md)
- [Architecture and execution](docs/architecture.md)
- [Development and validation commands](docs/development.md)
- [Current release gates](docs/release-status.md)

## Licensing

The project code is licensed under [GNU GPL version 2](LICENSE). The OEIS
tables in `tests/support/oeis/`, including `b367620.txt`, are separate
third-party test data under CC BY-SA 4.0. [Fixture attribution and scope](tests/support/oeis/README.md)

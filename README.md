# Number Compiler

Number Compiler computes exact sequence terms, digits, and other requested
properties. It supports reverse/add, `2rev10`, `5rev10`, Collatz, Antihydra,
primes, Fermat and Mersenne numbers, and Comma terms and fork decisions.

## Quickstart

From the repository root, with a Python 3.11 or newer virtual environment
active, install the package and try a few terms:

```sh
python -m pip install -e .
number-compiler --list-families
number-compiler 2rev10 --seed 120 --nth 1
number-compiler 5rev10 --seed 120 --nth 1
number-compiler comma --nth 1
number-compiler comma-branches --nth 1
```

The four queries print `42`, `105`, `20`, and `0`. The reversal operations
read the decimal digits backwards and multiply by 2 or 5. Comma terms start
at 20. The branch query returns 0 at the first fork because the smaller child
continues along the unique infinite path proved by the source-cycle release.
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

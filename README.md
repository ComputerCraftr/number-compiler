# Number Compiler

Number Compiler computes exact sequence terms, digits, and other requested
properties. It supports reverse/add, `2rev10`, `5rev10`, Collatz, Antihydra,
primes, Fermat and Mersenne numbers, and Comma terms and fork decisions.

## Quickstart

Activate a Python 3.11 or newer virtual environment and run these commands
from the repository root.

```sh
python -m pip install -e .
number-compiler --list-families
number-compiler 2rev10 --seed 120 --nth 1
number-compiler 5rev10 --seed 120 --nth 1
number-compiler comma --nth 1
number-compiler comma-branches --nth 1
```

The four queries print `42`, `105`, `20`, and `0`. The reversal operations
write the decimal digits backwards and multiply by 2 or 5. Comma terms
start at 20. The branch query returns 0 to select the smaller next term at
the first fork. [How Comma terms and forks work](docs/research/comma.md)

The [documentation index](docs/index.md) maps the CLI, family guides, proofs,
development tasks and current gate status.

## Where to read next

- [Current research findings and reading guides](docs/index.md#current-findings)
- [CLI and typed Python API](docs/cli.md)
- [Architecture and execution](docs/architecture.md)
- [Development and validation commands](docs/development.md)
- [Contributing changes](CONTRIBUTING.md)
- [Current release gates](docs/release-status.md)

## Licensing

The project code is licensed under GNU GPL version 2. The separate OEIS
test data are under CC BY-SA 4.0.
[Project license](LICENSE) · [Fixture attribution and scope](tests/support/oeis/README.md)

"""Fresh-process import checks for scalar, metadata and projected entry points."""

from __future__ import annotations

import sys


def _metadata(arguments: list[str]) -> None:
    from number_compiler.api.cli import main

    try:
        status: object = main(arguments)
    except SystemExit as error:
        status = error.code
    assert status == 0
    assert "number_compiler.resources.ledger" not in sys.modules
    assert "number_compiler.api.number_api" not in sys.modules
    assert "decimal" not in sys.modules
    assert not any(
        name.startswith("number_compiler.sequences.") for name in sys.modules
    )


def _prime() -> None:
    from number_compiler.api.cli import main

    assert main(["prime", "--nth", "20"]) == 0
    assert "number_compiler.api.number_api" not in sys.modules
    assert "number_compiler.api.cli_context" not in sys.modules
    assert "number_compiler.api.observation_adapters" not in sys.modules


def _projected() -> None:
    from number_compiler.api.number_api import NumberCompiler

    NumberCompiler()
    assert "number_compiler.arithmetic.formula.formula" not in sys.modules
    assert "number_compiler.sequences.power_numbers.numbers" not in sys.modules


def _collatz() -> None:
    from unittest.mock import patch

    modules = {
        "number_compiler.sequences.collatz.carry_boundary.innovation_port_moore": None
    }
    with patch.dict(sys.modules, modules):
        from number_compiler.api.cli import main

        assert main(["collatz", "--seed", "27", "--nth", "16"]) == 0


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["metadata", *arguments]:
            _metadata(arguments)
        case ["prime"]:
            _prime()
        case ["projected"]:
            _projected()
        case ["collatz"]:
            _collatz()
        case _:
            raise SystemExit("unknown scalar CLI import probe")

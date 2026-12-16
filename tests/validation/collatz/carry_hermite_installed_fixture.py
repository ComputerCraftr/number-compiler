"""Run against an isolated installed wheel."""

import json
from contextlib import redirect_stdout
from io import StringIO

from number_compiler.api.cli import main

seed = str((1 << 128) - 1)
args = [
    "collatz",
    "--seed",
    seed,
    "--nth",
    "0",
    "--no-value",
    "--info",
    "temporal.carry-hermite",
    "--temporal-hermite-demands",
    "1,134,2,134",
    "--temporal-hermite-start",
    "4",
    "--temporal-hermite-stride-log",
    "4",
    "--temporal-hermite-levels",
    "1",
    "--temporal-hermite-order",
    "2",
    "--format",
    "json",
]
with redirect_stdout(StringIO()) as out:
    assert main(args) == 0
packet = json.loads(out.getvalue())["info"]["temporal.carry-hermite"]
assert (packet["selected"], packet["hermite"]) == (0, 4)
assert packet["normalized_source"] == int(seed)

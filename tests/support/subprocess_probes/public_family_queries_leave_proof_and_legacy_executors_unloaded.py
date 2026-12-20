import json
import sys
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from number_compiler import (
    CollatzTermQuery,
    NumberCompiler,
    PoweredCollatzTerm,
    ReverseAddPoweredTerm,
)
from number_compiler.hashlife.actions.lazy_compiler import UnsupportedInterfaceError

rejected: list[str] = []
queries: tuple[Callable[[], int], ...] = (
    lambda: ReverseAddPoweredTerm(196, 2).digit(0),
    lambda: ReverseAddPoweredTerm(196, 2).width(),
    lambda: PoweredCollatzTerm(27, 2).digit(0),
    lambda: PoweredCollatzTerm(27, 2).width(),
    lambda: NumberCompiler().project(CollatzTermQuery(2, seed=27, radix=3)).digit(0),
)
for query in queries:
    try:
        query()
    except UnsupportedInterfaceError as error:
        rejected.append(str(error))
forbidden = (
    "devtools.verification.block_composed",
    "devtools.verification.block_runtime",
    "number_compiler.sequences.collatz.physical_kernel",
    "number_compiler.hashlife.execution.diamond_reverse_kernel",
    "devtools.verification.collatz_c4_reference",
)
print(
    json.dumps(
        {
            "loaded": [name for name in forbidden if name in sys.modules],
            "rejected": rejected,
        }
    )
)

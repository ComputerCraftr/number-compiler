import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import importlib.abc
import json

forbidden = {
    "number_compiler.resources.metric_records",
    "number_compiler.sequences.collatz.execution.block_power",
    "number_compiler.sequences.reverse_add.execution.power",
    "number_compiler.api.cylinder_observation",
    "number_compiler.api.sequence_compiler",
}
arguments = json.loads(sys.argv[1])
if arguments[0] in ("fermat", "mersenne") and "--info" in arguments:
    forbidden.remove("number_compiler.api.sequence_compiler")
    forbidden.update(
        {
            "number_compiler.sequences.collatz.execution.orbit",
            "number_compiler.sequences.reverse_add.carry_boundary.digits",
            "number_compiler.sequences.prime.lane_quotient",
        }
    )
if arguments[0] == "reverse-add":
    forbidden.remove("number_compiler.sequences.reverse_add.execution.power")
    # Shared primitive admission checks recognize the exact Collatz atom type.
    # Its module may load; neither family's large metric schema is demanded.
    forbidden.remove("number_compiler.sequences.collatz.execution.block_power")
if arguments[0] == "collatz":
    forbidden.remove("number_compiler.sequences.collatz.execution.block_power")


class RejectForeignRuntime(importlib.abc.MetaPathFinder):
    def find_spec(
        self, fullname: str, path: object = None, target: object = None
    ) -> None:
        if fullname in forbidden:
            raise AssertionError("unrequested runtime import: " + fullname)


sys.meta_path.insert(0, RejectForeignRuntime())
from number_compiler.api.cli import main  # noqa: E402

assert main(arguments) == 0

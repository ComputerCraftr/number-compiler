import importlib
import sys

importlib.import_module(
    "number_compiler.sequences.collatz.execution.temporal_run_executor"
)
assert (
    "number_compiler.sequences.collatz.carry_boundary.conditional_border_moore"
    not in sys.modules
)
assert (
    "number_compiler.sequences.collatz.execution.conditional_scheduler_adapter"
    not in sys.modules
)

import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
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

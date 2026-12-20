"""Check projection import does not load the observation executor."""

import importlib
import sys

importlib.import_module("number_compiler.sequences.antihydra.projection_fragments")
assert "number_compiler.hashlife.execution.source_bound_images" not in sys.modules

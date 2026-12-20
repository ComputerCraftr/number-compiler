"""Print the path of the installed native prime extension."""

import importlib

module = importlib.import_module("number_compiler.kernels._prime_count")
print(module.__file__)

"""Confirm the imported package is owned by the installed distribution."""

from importlib.metadata import distribution
from pathlib import Path

import number_compiler

dist = distribution("number-compiler")
files = dist.files
assert files is not None
owned = {Path(str(dist.locate_file(item))).resolve() for item in files}
assert number_compiler.__file__ is not None
assert Path(number_compiler.__file__).resolve() in owned

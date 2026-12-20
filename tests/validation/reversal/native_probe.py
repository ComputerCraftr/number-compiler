"""Build the same tracked C++20 probes that native quality checks."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

from number_compiler.kernels._native_build import CXX_STANDARD


def compile_probe(name: str, directory: Path) -> Path:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    header = (
        Path(__file__).resolve().parents[3]
        / "src/number_compiler/kernels/native_reverse"
    )
    source = Path(__file__).with_name(f"native_{name}.cpp")
    executable = directory / name
    subprocess.run(
        [compiler, CXX_STANDARD, "-I", str(header), str(source), "-o", str(executable)],
        check=True,
        capture_output=True,
        timeout=60,
    )
    return executable

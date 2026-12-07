"""Direct packed-leaf controls for both decimal multipliers."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

pytestmark = pytest.mark.validation


def test_packed_leaf_and_periodic_words(tmp_path: Path) -> None:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    executable = tmp_path / "dense_macro_leaf"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-DNUMBER_COMPILER_TEST_MACRO_REFUSAL",
            "-I",
            str(root / "src/number_compiler/kernels/native_reverse"),
            str(Path(__file__).with_name("native_dense_macro_leaf.cpp")),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        timeout=60,
    )
    subprocess.run([str(executable)], check=True, capture_output=True, timeout=60)

"""Direct packed-leaf controls for both decimal multipliers."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

pytestmark = pytest.mark.validation


@pytest.mark.parametrize(
    ("source", "flag"),
    [
        ("native_dense_macro_leaf.cpp", "-DNUMBER_COMPILER_TEST_MACRO_REFUSAL"),
        ("native_cartier_cap.cpp", "-DNUMBER_COMPILER_TEST_ACTION_CAP"),
    ],
)
def test_packed_leaf_and_periodic_words(tmp_path: Path, source: str, flag: str) -> None:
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
            flag,
            "-I",
            str(root / "src/number_compiler/kernels/native_reverse"),
            str(Path(__file__).with_name(source)),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        timeout=60,
    )
    subprocess.run([str(executable)], check=True, capture_output=True, timeout=60)

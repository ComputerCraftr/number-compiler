"""Direct packed-leaf controls for both decimal multipliers."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

pytestmark = pytest.mark.validation


@pytest.mark.parametrize(
    ("source", "flags"),
    [
        ("native_dense_macro_leaf.cpp", ("-DNUMBER_COMPILER_TEST_MACRO_REFUSAL",)),
        ("native_cartier_cap.cpp", ("-DNUMBER_COMPILER_TEST_ACTION_CAP",)),
        ("native_spatial_boundary.cpp", ()),
        ("native_paired_boolean.cpp", ()),
    ],
)
def test_packed_leaf_and_periodic_words(
    tmp_path: Path, source: str, flags: tuple[str, ...]
) -> None:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    executable = tmp_path / "dense_macro_leaf"
    extra = (
        [str(root / "src/number_compiler/kernels/native_reverse/rev10.cpp")]
        if source == "native_spatial_boundary.cpp"
        else []
    )
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            *flags,
            "-I",
            str(root / "src/number_compiler/kernels/native_reverse"),
            str(Path(__file__).with_name(source)),
            *extra,
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        timeout=60,
    )
    run = subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    )
    if source == "native_spatial_boundary.cpp":
        totals = run.stdout.strip().splitlines()[-1].split(",")
        assert totals[:-1] == ["total", "444440", "1784192", "111076", "5000"]
        assert int(totals[-1]) > 0

"""Word primitives retain independent bit, byte and ordered carry semantics."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

pytestmark = pytest.mark.validation


def test_native_shared_swar_word_and_carry_relations(tmp_path: Path) -> None:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    native = root / "src/number_compiler/kernels"
    executable = tmp_path / "shared_swar"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-I",
            str(native / "native_common"),
            "-I",
            str(native / "native_reverse"),
            str(Path(__file__).with_name("native_shared_swar.cpp")),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    subprocess.run([str(executable)], check=True, timeout=60)

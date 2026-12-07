"""Compile and run a bounded native test control."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest


def run_cpp_control(
    source: Path,
    executable: Path,
    *,
    includes: tuple[Path, ...] = (),
    defines: tuple[str, ...] = (),
    linked_sources: tuple[Path, ...] = (),
) -> str:
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            *(f"-D{define}" for define in defines),
            *(option for directory in includes for option in ("-I", str(directory))),
            str(source),
            *(str(linked) for linked in linked_sources),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    ).stdout

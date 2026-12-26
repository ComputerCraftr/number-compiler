"""The compiler wrapper captures the nonce from its own compiler process."""

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest


def test_wrapper_captures_real_clang_and_fresh_nonce(tmp_path: Path) -> None:
    compiler = shutil.which("clang++")
    if compiler is None:
        pytest.skip("Clang is required for the source import pilot")
    root = Path(__file__).resolve().parents[2]
    wrapper = root / "devtools/verification/clang_capture.py"
    source = tmp_path / "reflected_multiply_engine.cpp"
    source.write_text("constexpr int relative_cell(int value) { return value + 1; }\n")
    environment = {
        **os.environ,
        "NC_CAPTURE_CXX": str(Path(compiler).resolve()),
        "NC_CAPTURE_DIR": str(tmp_path),
        "NC_CAPTURE_NONCE": "fixture-nonce",
    }
    subprocess.run(
        [str(wrapper), "-std=c++20", "-c", str(source), "-o", str(tmp_path / "cell.o")],
        check=True,
        env=environment,
        timeout=20,
    )
    captures = list(tmp_path.glob("clang-carry-*.json"))
    assert len(captures) == 1
    capture = json.loads(captures[0].read_text())
    assert capture["invocation_nonce"] == "fixture-nonce"
    assert capture["relative_cell_ast"]["name"] == "relative_cell"
    assert any(
        Path(item["path"]) == source.resolve() for item in capture["dependencies"]
    )

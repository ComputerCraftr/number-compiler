"""The compiler wrapper captures the nonce from its own compiler process."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest


def test_wrapper_captures_real_clang_and_fresh_nonce(tmp_path: Path) -> None:
    compiler = shutil.which("clang++")
    if compiler is None:
        pytest.skip("Clang is required for the source import pilot")
    root = Path(__file__).resolve().parents[2]
    wrapper = root / "devtools/clang_carry_compiler.py"
    source = tmp_path / "reflected_multiply_engine.cpp"
    source.write_text(
        "constexpr int relative_cell(int value) { return value + 1; }\n"
        "int dense_wave(int value) { return value; }\n"
    )
    environment = {
        **os.environ,
        "NC_CAPTURE_CXX": str(Path(compiler).resolve()),
        "NC_CAPTURE_DIR": str(tmp_path),
        "NC_CAPTURE_NONCE": "fixture-nonce",
    }
    obj = tmp_path / "reflected_multiply_engine.o"
    subprocess.run(
        [str(wrapper), "-std=c++20", "-c", str(source), "-o", str(obj)],
        check=True,
        env=environment,
        timeout=20,
    )
    captures = list(tmp_path.glob("clang-carry-*.json"))
    assert len(captures) == 1
    capture = json.loads(captures[0].read_text())
    assert capture["invocation_nonce"] == "fixture-nonce"
    assert capture["relative_cell_ast"]["name"] == "relative_cell"
    assert capture["dense_wave_ast"]["name"] == "dense_wave"
    assert any(
        Path(item["path"]) == source.resolve() for item in capture["dependencies"]
    )
    for name in ("_reflected_multiply", "_reverse_quotients"):
        subprocess.run(
            [
                str(wrapper),
                "-dynamiclib" if sys.platform == "darwin" else "-shared",
                str(obj),
                "-o",
                str(tmp_path / f"{name}.abi.so"),
            ],
            check=True,
            env=environment,
            timeout=20,
        )
    links = [
        json.loads(path.read_text())
        for path in tmp_path.glob("clang-carry-link-*.json")
    ]
    assert len(links) == 2
    assert all(link["object_sha256"] == capture["object_sha256"] for link in links)
    assert all(link["invocation_nonce"] == "fixture-nonce" for link in links)

"""The proposal checker refuses altered or unsupported typed carry expressions."""

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from devtools.verification.clang_carry_ast import check_relative_cell


def _ast(source: str) -> dict[str, object]:
    compiler = shutil.which("clang++")
    if compiler is None:
        pytest.skip("Clang is required for the source import pilot")
    result = subprocess.run(
        [
            compiler,
            "-x",
            "c++",
            "-std=c++20",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=relative_cell",
            "-",
        ],
        input=source,
        text=True,
        check=True,
        capture_output=True,
        timeout=20,
    )
    return json.loads(result.stdout)


def test_typed_carry_ast_rejects_macro_changed_operator_and_unsupported() -> None:
    source = (
        Path(__file__).resolve().parents[2]
        / "src/number_compiler/kernels/native_reverse/relative_return.hpp"
    ).read_text()
    function = source.split("constexpr int relative_cell", 1)[1].split(
        "inline unsigned relative_matches", 1
    )[0]
    function = "constexpr int relative_cell" + function
    check_relative_cell(_ast(function))
    variants = (
        "#define base renamed_base\n" + function,
        function.replace("digit % base", "digit / base", 1),
        function.replace("return (multiplier", "return -(multiplier", 1),
    )
    for variant in variants:
        with pytest.raises(ValueError):
            check_relative_cell(_ast(variant))

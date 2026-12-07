"""Word primitives retain independent bit, byte and ordered carry semantics."""

from __future__ import annotations

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_shared_swar_word_and_carry_relations(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    native = root / "src/number_compiler/kernels"
    run_cpp_control(
        Path(__file__).with_name("native_shared_swar.cpp"),
        tmp_path / "shared_swar",
        includes=(native / "native_common", native / "native_reverse"),
    )

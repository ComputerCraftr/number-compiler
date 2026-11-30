"""Measured native admission keeps the portable and bounded paths available."""

import platform
import sys

import pytest

from number_compiler.sequences.five_reverse.packed_two_step import admits_native


@pytest.mark.parametrize(
    ("value", "steps", "expected"),
    (
        (73, 511, False),
        (73, 512, True),
        (120, 1024, True),
        (73, 1025, False),
        (0, 512, False),
        (1 << 512, 512, False),
    ),
)
def test_linux_auto_admission_boundary(
    monkeypatch: pytest.MonkeyPatch, value: int, steps: int, expected: bool
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", raising=False)
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(platform, "machine", lambda: "x86_64")
    assert admits_native(value, steps) is expected
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", "0")
    assert not admits_native(value, steps)

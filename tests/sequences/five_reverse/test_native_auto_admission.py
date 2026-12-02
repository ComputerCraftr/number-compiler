"""Measured native admission keeps the portable and bounded paths available."""

import platform
import sys

import pytest

from number_compiler.sequences.five_reverse.packed_two_step import admits_native


@pytest.mark.parametrize(
    ("machine", "value", "steps", "expected"),
    (
        ("x86_64", 73, 511, False),
        ("x86_64", 73, 512, True),
        ("x86_64", 120, 1024, True),
        ("x86_64", 73, 1025, False),
        ("x86_64", 0, 512, False),
        ("x86_64", 1 << 512, 512, False),
        ("aarch64", 73, 1023, False),
        ("aarch64", 73, 1024, True),
        ("aarch64", 196, 4096, True),
        ("aarch64", 73, 4097, False),
        ("aarch64", 0, 1024, False),
        ("aarch64", 1 << 512, 1024, False),
    ),
)
def test_linux_auto_admission_boundary(
    monkeypatch: pytest.MonkeyPatch,
    machine: str,
    value: int,
    steps: int,
    expected: bool,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", raising=False)
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(platform, "machine", lambda: machine)
    assert admits_native(value, steps) is expected
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_5REV10_NATIVE", "0")
    assert not admits_native(value, steps)

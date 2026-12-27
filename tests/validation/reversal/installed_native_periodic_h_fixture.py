"""Installed source-bound native period hit and funded fallback control."""

from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction
from pathlib import Path
from types import FrameType
from typing import cast

import number_compiler
from number_compiler import kernels
from number_compiler.sequences.double_reverse.radix_window import root_even_band


def encoded_source(second: int = 4) -> int:
    value = 0
    for digit in (9, second) * 5:
        value = 14 * value + digit
    return value


def read(work: int) -> tuple[int, ...]:
    encoded = encoded_source()
    source = Fraction(encoded * encoded + 1)
    return root_even_band(
        source,
        12,
        -33,
        28,
        max_steps=12,
        max_state_bits=4096,
        max_work=work,
        radix=14,
        multiplier=2,
    )


def traced_reads() -> tuple[tuple[int, ...], tuple[int, ...], list[str]]:
    previous = sys.getprofile()
    calls: list[str] = []

    def trace(_frame: FrameType, event: str, arg: object) -> None:
        if event == "c_call":
            name = getattr(arg, "__name__", "")
            if name in ("checked_radix_window", "checked_periodic_radix_window"):
                calls.append(name)

    sys.setprofile(trace)
    try:
        actual = read(20_000)
        tight = read(2500)
    finally:
        sys.setprofile(previous)
    return actual, tight, calls


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("native", "pure"))
    args = parser.parse_args()
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("package is not installed in the active environment")
    module = kernels.reflected_multiply_module()
    action = getattr(module, "checked_periodic_radix_window", None)
    native = callable(action)
    if native != (args.mode == "native"):
        raise ValueError("installed periodic H inventory differs")
    os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", None)
    expected = read(20_000)
    if expected != (0,) * 24 + (9, 4, 9, 4):
        raise ValueError("literal ordered response differs")
    os.environ["NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"] = "1"
    actual, tight, calls = traced_reads()
    expected_calls = (
        ["checked_periodic_radix_window", "checked_radix_window"] if native else []
    )
    if actual != expected or tight != expected or calls != expected_calls:
        raise ValueError("installed periodic query or funding fallback differs")
    metrics: tuple[object, ...] | None = None
    if callable(action):
        packet: object = action(encoded_source(), 14, 2, 40, 6, True)
        if type(packet) is not tuple:
            raise ValueError("installed periodic packet is missing")
        fields = cast(tuple[object, ...], packet)
        if fields[3:6] != (40, 240, 4) or fields[7:] != (31, 8, 4, 6, 1, 6):
            raise ValueError("installed periodic work differs")
        metrics = fields[3:6] + fields[7:]
    print(
        json.dumps(
            {"mode": args.mode, "calls": calls, "metrics": metrics}, sort_keys=True
        )
    )


if __name__ == "__main__":
    main()

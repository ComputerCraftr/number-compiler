"""Installed CLI route probe that rejects the exact-path fallback."""

from __future__ import annotations

import sys
from importlib.metadata import distribution
from pathlib import Path

import number_compiler
from number_compiler.sequences.double_reverse import translated_source


def reject_fallback(*_args: object, **_kwargs: object) -> object:
    raise AssertionError("certified rail did not handle the requested band")


def main() -> int:
    dist = distribution("number-compiler")
    assert dist.files is not None and number_compiler.__file__ is not None
    owned = {Path(str(dist.locate_file(item))).resolve() for item in dist.files}
    assert Path(number_compiler.__file__).resolve() in owned
    translated_source.read_digit_band = reject_fallback  # type: ignore[assignment]
    (entry,) = dist.entry_points.select(group="console_scripts", name="number-compiler")
    return int(entry.load()())


if __name__ == "__main__":
    sys.exit(main())

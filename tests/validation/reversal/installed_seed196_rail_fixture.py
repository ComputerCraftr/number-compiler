"""Installed CLI route probe that rejects the exact-path fallback."""

from __future__ import annotations

import runpy
import sys
from importlib.metadata import distribution
from pathlib import Path

from number_compiler.sequences.double_reverse import translated_source


def reject_fallback(*_args: object, **_kwargs: object) -> object:
    raise AssertionError("certified rail did not handle the requested band")


def main() -> int:
    owner = (
        Path(__file__).resolve().parents[2]
        / "support/subprocess_probes/installed_package_owner.py"
    )
    runpy.run_path(str(owner))
    dist = distribution("number-compiler")
    translated_source.read_digit_band = reject_fallback  # type: ignore[assignment]
    (entry,) = dist.entry_points.select(group="console_scripts", name="number-compiler")
    return int(entry.load()())


if __name__ == "__main__":
    sys.exit(main())

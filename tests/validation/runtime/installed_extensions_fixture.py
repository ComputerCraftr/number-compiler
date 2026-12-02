"""Import exactly the native extensions requested in an isolated wheel."""

from __future__ import annotations

import importlib
import sys
import sysconfig
from pathlib import Path


def main() -> None:
    roots = tuple(
        Path(sysconfig.get_path(key)).resolve() for key in ("purelib", "platlib")
    )
    for name in sys.argv[1:]:
        module = importlib.import_module(f"number_compiler.kernels.{name}")
        assert module.__file__ is not None
        assert any(
            Path(module.__file__).resolve().is_relative_to(root) for root in roots
        )


if __name__ == "__main__":
    main()

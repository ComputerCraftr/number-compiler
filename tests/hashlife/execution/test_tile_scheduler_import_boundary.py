"""The source-image scheduler path does not import physical execution."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path


def test_source_only_scheduler_rejects_physical_import_fanout() -> None:
    program = (
        Path(__file__).resolve().parents[3]
        / "tests/support/subprocess_probes/source_only_scheduler_rejects_physical_import_fanout.py"
    )
    subprocess.run(
        [sys.executable, "-I", str(program)],
        check=True,
        capture_output=True,
        text=True,
    )

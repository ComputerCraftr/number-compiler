"""Build and check a wheel from clean staging, with metadata-derived filenames."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from devtools.checks.installed_distribution import (
    requested_extensions,
    verify_wheel,
)
from devtools.paths import report_directory, repository_root
from devtools.runs import run_reported
from number_compiler.kernels._native_build import EXTENSION_FLAGS


def _report_stage(stage: str) -> None:
    """Expose the current packaging phase to the standard command guard."""
    print(f"package-stage: {stage}", file=sys.stderr, flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cycle-native-export", type=Path)
    parser.add_argument(
        "--all-native-extensions",
        action="store_true",
        help="build and verify all available native extensions",
    )
    options = parser.parse_args()
    extensions = (
        tuple(EXTENSION_FLAGS)
        if options.all_native_extensions
        else requested_extensions()
    )
    environment = (
        {**os.environ, **dict.fromkeys(EXTENSION_FLAGS.values(), "1")}
        if options.all_native_extensions
        else None
    )
    root = repository_root()
    output = report_directory("devtools.checks.package_release")
    with tempfile.TemporaryDirectory(prefix="number-compiler-package-") as directory:
        staging = Path(directory)
        _report_stage("staging:start")
        for name in (
            "pyproject.toml",
            "setup.py",
            "MANIFEST.in",
            "README.md",
            "LICENSE",
        ):
            shutil.copy2(root / name, staging / name)
        shutil.copytree(
            root / "src",
            staging / "src",
            ignore=shutil.ignore_patterns(
                "__pycache__", "*.egg-info", ".DS_Store", "._*", "*.so", "*.pyd"
            ),
        )
        _report_stage("staging:complete")
        _report_stage("wheel-build:start")
        subprocess.run(
            (
                sys.executable,
                "-m",
                "pip",
                "wheel",
                "--no-deps",
                "--wheel-dir",
                str(output),
                str(staging),
            ),
            check=True,
            env=environment,
        )
        _report_stage("wheel-build:complete")
    wheels = tuple(output.glob("*.whl"))
    if len(wheels) != 1:
        raise ValueError("clean staging must produce exactly one wheel")
    _report_stage("wheel-verification:start")
    result = verify_wheel(
        wheels[0],
        extensions=extensions,
        source_cycle_native_export=options.source_cycle_native_export,
    )
    _report_stage("wheel-verification:complete")
    _report_stage("report-write:start")
    (output / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    _report_stage("report-write:complete")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

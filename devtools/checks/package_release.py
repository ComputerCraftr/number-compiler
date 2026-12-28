"""Build and check a wheel from clean staging, with metadata-derived filenames."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Mapping
from pathlib import Path

from devtools.checks.guard_output import python_argv, python_child_environment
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


def reproducible_wheel_environment(
    base: Mapping[str, str], overrides: Mapping[str, str], *, platform: str
) -> dict[str, str]:
    """Normalize wheel timestamps and omit nondeterministic Darwin debug maps."""
    environment = python_child_environment(
        {**base, **overrides, "SOURCE_DATE_EPOCH": "315532800"}
    )
    if platform == "darwin":
        environment["LDFLAGS"] = (environment.get("LDFLAGS", "") + " -Wl,-S").strip()
    return environment


def package_command(output: Path) -> tuple[str, ...]:
    """Build the guarded package-stage command for the release runner."""
    return (
        sys.executable,
        "-m",
        "devtools.checks.package_release",
        "--output-dir",
        str(output),
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cycle-native-export", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--all-native-extensions",
        action="store_true",
        help="build and verify all available native extensions",
    )
    mode.add_argument(
        "--pure-python", action="store_true", help="build without any native extensions"
    )
    parser.add_argument(
        "--retain-installation",
        action="store_true",
        help="keep the verified environment for this run's installed tests",
    )
    options = parser.parse_args()
    if options.all_native_extensions:
        extensions = tuple(EXTENSION_FLAGS)
        overrides = dict.fromkeys(EXTENSION_FLAGS.values(), "1")
    elif options.pure_python:
        extensions = ()
        overrides = dict.fromkeys(EXTENSION_FLAGS.values(), "0")
    else:
        extensions = requested_extensions()
        overrides = {}
    environment = reproducible_wheel_environment(
        os.environ, overrides, platform=sys.platform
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
            python_argv(
                "source",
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
        retained_installation=output / "installed"
        if options.retain_installation
        else None,
    )
    _report_stage("wheel-verification:complete")
    _report_stage("report-write:start")
    (output / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    _report_stage("report-write:complete")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

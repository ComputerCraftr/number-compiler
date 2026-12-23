"""Standalone diagnostic; creates no release lane origin."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from devtools.checks.acceptance_native import installed_test_paths
from devtools.checks.bounded_release_evidence import (
    validate_bounded_release,
)
from devtools.checks.durable_receipts import ensure_private_run_store
from devtools.checks.pytest_commands import UNIT_MARK
from devtools.checks.pytest_plan import run_pytest_workers
from devtools.checks.pytest_resume_execution import (
    python_installation_root,
    turn_environment,
)
from devtools.checks.pytest_resume_runner import run_bounded_attempts
from devtools.checks.pytest_shard_origin import capture_origin_context
from devtools.checks.release import execute
from devtools.checks.release_budget import landing_slot, release_scratch, wall_budget
from devtools.checks.seal_supervisor import supervised_seal
from devtools.checks.test_run_evidence import PLAN_SELECTED, validate_worker_guards
from devtools.checks.validation_policy import PYTHON_SUITE, evidence_limits
from devtools.git_source import git_source
from devtools.runs import EvidenceRun, tool_versions


def main(arguments: list[str]) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (
        "repository",
        "revision",
        "archive",
        "wheel-receipt",
        "venvs",
        "lease",
        "native-sha256",
        "pure-sha256",
    ):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args(arguments)
    started = time.monotonic()
    root = Path(args.repository).resolve()
    if Path.cwd().resolve() != root.resolve():
        raise ValueError("wrong diagnostic checkout")
    if git_source(root).commit != args.revision or git_source(root).dirty:
        raise ValueError("dirty or wrong diagnostic revision")
    archive = Path(args.archive).resolve()
    prior = Path(args.wheel_receipt).resolve()
    wheel_paths: list[Path] = []
    for kind in ("native", "pure"):
        (wheel,) = (prior / f"package-{kind}/checks/package_release").glob("*.whl")
        wheel_paths.append(wheel)
    expected = (args.native_sha256, args.pure_sha256)
    for wheel, digest in zip(wheel_paths, expected, strict=True):
        if (
            wheel.is_symlink()
            or hashlib.sha256(wheel.read_bytes()).hexdigest() != digest
        ):
            raise ValueError("wheel digest mismatch")
    os.environ["NUMBER_COMPILER_RECEIPT_ROOT"] = str(archive / "receipts")
    output = ensure_private_run_store(root) / ("diagnostic-" + str(time.time_ns()))
    with (
        wall_budget(started, 300),
        landing_slot(Path(args.lease)),
        release_scratch(root),
        tempfile.TemporaryDirectory(
            prefix="diagnostic-", dir=Path(args.venvs).resolve(strict=True)
        ) as name_of_scratch,
    ):
        home = Path(name_of_scratch)
        for name, wheel in zip(("native", "pure"), wheel_paths, strict=True):
            venv = home / name
            subprocess.run(
                [sys.executable, "-m", "venv", "--without-pip", str(venv)],
                check=True,
                timeout=15,
            )
            subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "pip",
                    "--python",
                    str(venv / "bin/python"),
                    "install",
                    "--no-compile",
                    "--no-deps",
                    "--no-index",
                    str(wheel),
                ],
                check=True,
                timeout=15,
            )
        install_seconds = time.monotonic() - started
        run = None
        try:
            with (
                installed_test_paths(
                    home / "native/bin/python", home / "pure/bin/python"
                ),
                EvidenceRun(
                    root=root,
                    output_dir=output,
                    limits=evidence_limits(),
                    evidence_mode="acceptance",
                    durable_repository=root,
                ) as run,
            ):
                unit_start = time.monotonic()
                if not run_pytest_workers(
                    run,
                    "unit",
                    ("tests",),
                    UNIT_MARK,
                    1,
                    PYTHON_SUITE,
                    True,
                    execute=execute,
                ):
                    raise ValueError("unit failed")
                validate_worker_guards(
                    run.path / "unit.xml",
                    git_source(root).as_dict(),
                    PLAN_SELECTED,
                    run.manifest["steps"],
                )
                unit_seconds = time.monotonic() - unit_start
                context_start = time.monotonic()
                run.ensure_durable_directory("bounded")
                directory = run.path / "bounded"
                roots = {
                    "runner": Path(sys.prefix).resolve(),
                    "toolchain": python_installation_root(Path(sys.base_prefix)),
                    "native": home / "native",
                    "pure": home / "pure",
                }
                env = turn_environment(root, {})
                context = capture_origin_context(
                    root,
                    directory,
                    wheels=(wheel_paths[0], wheel_paths[1]),
                    runtime_roots=roots,
                    tool_versions=tool_versions(root),
                    base_environment=env,
                    durable=True,
                    durable_run=run,
                )
                context_seconds = time.monotonic() - context_start
                attempts_start = time.monotonic()
                plan, attempts = run_bounded_attempts(
                    context, environment={}, weights={}
                )
                if len(plan) != 1 or len(attempts) != 1:
                    raise ValueError("expected one validation shard")
                attempts_seconds = time.monotonic() - attempts_start
                seal_start = time.monotonic()
                from devtools.checks.shard_reuse_inputs import prepare_shard_inputs

                prepare_shard_inputs(context)
                if not (directory / "shard-inputs.json").is_file():
                    raise ValueError("missing diagnostic shard inputs")
                step = supervised_seal(context, timeout=60)
                seal_seconds = time.monotonic() - seal_start
                validate_start = time.monotonic()
                report, _ = validate_bounded_release(
                    run.path,
                    step,
                    context.source,
                    {"native": context.wheels[0], "pure": context.wheels[1]},
                )
                if report["tests"] != 1:
                    raise ValueError("expected one validation test")
                run.record(step)
                print(
                    json.dumps(
                        {
                            "diagnostic": True,
                            "source": context.source,
                            "report": report,
                            "directory": str(output),
                            "timings": {
                                "install": install_seconds,
                                "unit": unit_seconds,
                                "context": context_seconds,
                                "attempts": attempts_seconds,
                                "seal": seal_seconds,
                                "validation": time.monotonic() - validate_start,
                                "total": time.monotonic() - started,
                            },
                        }
                    ),
                    flush=True,
                )
        finally:
            if run is not None:
                run.close_durable()

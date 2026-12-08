"""Run and join bounded native quality stages through the release guard."""

import hashlib
import json
import shutil
import sys
from collections.abc import Callable
from pathlib import Path

from devtools.git_source import git_source
from devtools.runs import EvidenceRun

SHARDS = 8


def verify_native_quality_shards(root: Path, directories: list[Path]) -> None:
    """Require one complete, identical source/tool-bound plan across all shards."""
    source = git_source(root).as_dict()
    if (
        source["git_dirty"]
        or len(directories) != SHARDS
        or len(set(directories)) != SHARDS
    ):
        raise ValueError("native quality requires distinct clean-source shard receipts")
    reference_plan: object = None
    reference_tools: object = None
    reference_formatter: object = None
    seen: set[str] = set()
    for index, directory in enumerate(directories):
        manifest = json.loads((directory / "manifest.json").read_text())
        worker = directory / "native-quality-workers"
        shard = json.loads((worker / "shard.json").read_text())
        plan = json.loads((worker / "plan.json").read_text())
        outcomes = json.loads((worker / "outcomes.json").read_text())
        if not isinstance(shard, dict) or not isinstance(manifest, dict):
            raise ValueError("native quality shard metadata malformed")
        if (
            manifest.get("outcome") != "completed"
            or not manifest.get("finished_at")
            or manifest.get("git_source_before") != source
            or manifest.get("git_source_after") != source
        ):
            raise ValueError("native quality shard source or outcome mismatch")
        command = manifest.get("command")
        if not isinstance(command, list) or not all(
            isinstance(arg, str) for arg in command
        ):
            raise ValueError("native quality shard command is malformed")
        required = (
            ("--shard-index", str(index)),
            ("--shard-count", str(SHARDS)),
            ("--output-dir", str(directory)),
        )
        if any(
            command.count(flag) != 1
            or command[command.index(flag) + 1 : command.index(flag) + 2] != [value]
            for flag, value in required
        ):
            raise ValueError("native quality shard command does not match its receipt")
        if not isinstance(plan, list) or not plan or not isinstance(outcomes, list):
            raise ValueError("native quality shard plan or outcomes malformed")
        digest = hashlib.sha256(json.dumps(plan).encode()).hexdigest()
        if (
            type(shard.get("index")) is not int
            or type(shard.get("count")) is not int
            or shard.get("index") != index
            or shard.get("count") != SHARDS
            or shard.get("plan_sha256") != digest
        ):
            raise ValueError("native quality shard identity mismatch")
        if reference_plan is None:
            reference_plan, reference_tools = plan, shard.get("tool_sha256")
            reference_formatter = shard.get("formatter")
        if (
            plan != reference_plan
            or not reference_tools
            or shard.get("tool_sha256") != reference_tools
            or shard.get("formatter") != reference_formatter
        ):
            raise ValueError("native quality shard plan or tools differ")
        names = [
            entry[0] for entry in plan if isinstance(entry, list) and len(entry) == 2
        ]
        if (
            len(names) != len(plan)
            or not all(isinstance(name, str) for name in names)
            or len(set(names)) != len(names)
        ):
            raise ValueError("native quality plan contains invalid jobs")
        expected = names[index::SHARDS]
        actual: list[str] = []
        for entry in outcomes:
            if (
                not isinstance(entry, dict)
                or type(entry.get("returncode")) is not int
                or entry.get("returncode") != 0
            ):
                raise ValueError("native quality worker failed or is malformed")
            name = entry.get("name")
            if not isinstance(name, str):
                raise ValueError("native quality worker name is malformed")
            actual.append(name)
        if (
            shard.get("jobs") != expected
            or len(actual) != len(expected)
            or set(actual) != set(expected)
            or seen.intersection(actual)
        ):
            raise ValueError("native quality shard has incomplete or duplicate results")
        if any(not (worker / name / "stdout.log").is_file() for name in actual):
            raise ValueError("native quality worker log is missing")
        seen.update(actual)
    assert isinstance(reference_plan, list)
    if seen != {entry[0] for entry in reference_plan}:
        raise ValueError("native quality coverage is incomplete")
    assert isinstance(reference_tools, dict)
    if not isinstance(reference_formatter, str) or not all(
        isinstance(entry[1], list) and entry[1] and isinstance(entry[1][0], str)
        for entry in reference_plan
    ):
        raise ValueError("native quality tool plan is malformed")
    if set(reference_tools) != {entry[1][0] for entry in reference_plan} | {
        reference_formatter
    }:
        raise ValueError("native quality tool coverage is incomplete")
    for tool, digest in reference_tools.items():
        resolved = shutil.which(tool)
        if resolved is None:
            raise ValueError("native quality tool disappeared")
        with Path(resolved).open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
                raise ValueError("native quality tool changed")


def native_quality_stages(
    run: EvidenceRun, execute: Callable[..., bool], *, acceptance: bool
) -> bool:
    directories = [
        run.path / f"native-quality-shard-{index}" for index in range(SHARDS)
    ]
    passed = True
    for index, directory in enumerate(directories):
        command = [
            sys.executable,
            "-m",
            "devtools.checks.native_reverse_quality",
            "--shard-index",
            str(index),
            "--shard-count",
            str(SHARDS),
            "--output-dir",
            str(directory),
        ]
        if sys.platform.startswith("linux"):
            command.extend(("--linux-compiler", "g++"))
        passed = (
            execute(
                run, f"native-quality-{index}", tuple(command), acceptance=acceptance
            )
            and passed
        )
    try:
        verify_native_quality_shards(run.root, directories)
    except (OSError, ValueError, TypeError, KeyError, json.JSONDecodeError) as error:
        run.record(
            {
                "name": "native-quality-coverage",
                "outcome": "failed",
                "detail": str(error),
            }
        )
        return False
    run.record(
        {"name": "native-quality-coverage", "outcome": "completed", "shards": SHARDS}
    )
    return passed

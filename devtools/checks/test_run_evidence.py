"""Validate reusable passing pytest evidence against this exact source tree."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import xml.etree.ElementTree as ET
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path

from devtools.checks.host_platform import host_platform
from devtools.checks.pytest_commands import RELEASE_MARK, UNIT_MARK
from devtools.checks.validation_policy import PYTHON_MEMORY_BYTES, PYTHON_SUITE_SECONDS
from devtools.git_source import GitSource, git_source
from devtools.paths import repository_root
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

GIT_COMMIT_BEFORE = "number_compiler_git_commit_before"
GIT_COMMIT_AFTER = "number_compiler_git_commit_after"
GIT_TREE_BEFORE = "number_compiler_git_tree_before"
GIT_TREE_AFTER = "number_compiler_git_tree_after"
GIT_OBJECT_FORMAT_BEFORE = "number_compiler_git_object_format_before"
GIT_OBJECT_FORMAT_AFTER = "number_compiler_git_object_format_after"
GIT_DIRTY_BEFORE = "number_compiler_git_dirty_before"
GIT_DIRTY_AFTER = "number_compiler_git_dirty_after"
PROVENANCE_MODE = "number_compiler_provenance_mode"
PROVENANCE_MODE_ENV = "NUMBER_COMPILER_EVIDENCE_MODE"
HOST_CAPABILITIES = "number_compiler_host_capabilities"
MANIFEST = "number_compiler_test_manifest"
NODE_ID = "number_compiler_nodeid"
EXECUTION_MODE = "number_compiler_execution_mode"
PLAN_FULL = "parallel-plan-release"
PLAN_SELECTED = "parallel-plan-selected"


def validate_python_worker_plan(
    requested_workers: int,
    request: Mapping[str, object] | None,
    report: Mapping[str, object],
) -> None:
    """Require the complete release selection and an honest effective worker cap."""
    effective = report.get("workers")
    if (
        request is None
        or request.get("suite") != "all"
        or request.get("selectors") != ["tests"]
        or request.get("mark") != RELEASE_MARK
        or request.get("workers") != requested_workers
        or type(effective) is not int
        or not 1 <= effective <= requested_workers
    ):
        raise ValueError("Python pytest worker request or effective plan is invalid")


def validate_pyright_runtime(step: Mapping[str, object], directory: Path) -> None:
    """Bind the shared bundled runtime identity to the guarded output receipt."""
    from devtools.checks.pyright_guard import BUNDLED_SHA256
    from verified_tooling.quality.pyright_runtime import NODE, PYRIGHT

    path = directory / "pyright-bundled-verify.log"
    if path.is_symlink() or not path.is_file():
        raise ValueError("missing bundled Pyright runtime receipt")
    try:
        value: object = json.loads(path.read_bytes())
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError("invalid bundled Pyright runtime receipt") from error
    payload = string_keyed_mapping(value)
    if payload is None or set(payload) != {
        "pyright",
        "bundle_sha256",
        "node",
        "node_sha256",
    }:
        raise ValueError("invalid bundled Pyright runtime identity")
    node_hash = payload.get("node_sha256")
    if (
        payload.get("pyright") != PYRIGHT
        or payload.get("bundle_sha256") != BUNDLED_SHA256
        or payload.get("node") != NODE
        or not isinstance(node_hash, str)
        or len(node_hash) != 64
        or any(char not in "0123456789abcdef" for char in node_hash)
        or step.get("process_outcome") != "completed"
        or step.get("cleanup_confirmed") is not True
        or step.get("log_complete") is not True
        or step.get("promoted_log_sha256") != file_sha256(path)
    ):
        raise ValueError("bundled Pyright runtime identity or receipt hash differs")


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _string_list(value: object) -> tuple[str, ...] | None:
    if not is_object_list(value):
        return None
    result: list[str] = []
    for item in value:
        if type(item) is not str:
            return None
        result.append(item)
    return tuple(result)


def _json_object_list(value: object) -> tuple[Mapping[str, object], ...] | None:
    if not is_object_list(value):
        return None
    result: list[Mapping[str, object]] = []
    for item in value:
        mapping = string_keyed_mapping(item)
        if mapping is None:
            return None
        result.append(mapping)
    return tuple(result)


def _step_runs_command(value: Mapping[str, object], expected: str) -> bool:
    command = value.get("command")
    commands = _string_list(command)
    return commands is not None and expected in commands


def classify_execution_mode(
    *,
    parallel: bool,
    keyword: str,
    mark_expression: str,
    deselected: bool,
    last_failed: bool,
    collection_args: tuple[str, ...],
) -> str:
    """Classify pytest evidence without treating a selected run as complete.

    The two maintained partitions have deliberately exact marker expressions.
    Any additional selection, alternate marker expression, or narrower path is
    ordinary targeted evidence.  The repository root selector is equivalent to
    pytest's configured default test path; a subdirectory or node ID is not.
    """
    if parallel:
        return "parallel"
    root_selection = collection_args in ((), ("tests",))
    if keyword or deselected or last_failed or not root_selection:
        return "serial-selected"
    normalized_mark = " ".join(mark_expression.split())
    if normalized_mark in ("not validation", UNIT_MARK):
        return "serial-unit"
    if normalized_mark == "validation":
        return "serial-validation"
    if not normalized_mark:
        return "serial-unfiltered"
    return "serial-selected"


def pytest_environment() -> dict[str, str]:
    from devtools.checks.guard_output import python_child_environment

    environment = python_child_environment(os.environ)
    environment.pop("PYTEST_ADDOPTS", None)
    environment.pop("PYTEST_PLUGINS", None)
    environment["PYTEST_DISABLE_PLUGIN_AUTOLOAD"] = "1"
    return environment


def minimal_selectors(selectors: tuple[str, ...]) -> tuple[str, ...]:
    """A requested file already includes its separately listed test functions."""
    unique = tuple(dict.fromkeys(selectors))
    return tuple(
        selector
        for selector in unique
        if not any(
            selector != other and (selector.startswith((other + "::", other + "[")))
            for other in unique
        )
    )


@dataclass(frozen=True, slots=True)
class _EvidenceSnapshot:
    """The validated values from one JUnit read and one source inspection."""

    durations: tuple[tuple[str, float], ...]
    source: GitSource
    provenance_mode: str
    execution_mode: str | None
    suite_time: str | None


def validate_evidence(
    path: Path,
    root: Path,
    required: tuple[str, ...] | None = None,
    *,
    require_clean: bool = True,
    require_acceptance: bool = False,
    require_acceptance_verified: bool | None = None,
) -> dict[str, float]:
    """Validate JUnit and return durations; acceptance reuse requires a run manifest.

    ``require_acceptance_verified=False`` is reserved for the release runner's
    in-flight JUnit check, before detached-worktree cleanup has completed.
    """
    snapshot = _validate_evidence_snapshot(
        path,
        root,
        required,
        require_clean=require_clean,
        require_acceptance=require_acceptance,
        require_acceptance_verified=require_acceptance_verified,
    )
    return dict(snapshot.durations)


def _validate_evidence_snapshot(
    path: Path,
    root: Path,
    required: tuple[str, ...] | None,
    *,
    require_clean: bool,
    require_acceptance: bool,
    require_acceptance_verified: bool | None,
) -> _EvidenceSnapshot:
    _, suite = _read_junit_suite(path)
    return _validate_junit_suite(
        path,
        suite,
        root,
        required,
        require_clean=require_clean,
        require_acceptance=require_acceptance,
        require_acceptance_verified=require_acceptance_verified,
    )


def _read_junit_suite(path: Path) -> tuple[ET.Element, ET.Element]:
    tree = ET.parse(path).getroot()
    suites = tuple(tree.iter("testsuite"))
    if len(suites) != 1:
        raise ValueError("evidence requires one complete pytest suite")
    return tree, suites[0]


def validate_worker_junit(
    path: Path,
    root: Path,
    required: tuple[str, ...],
    *,
    execution_mode: str,
    provenance_mode: str,
    verified_source: GitSource | None = None,
) -> tuple[ET.Element, dict[str, ET.Element]]:
    """Return the exact validated XML elements for in-flight worker merging."""
    tree, suite = _read_junit_suite(path)
    if tree.find("testsuite") is not suite:
        raise ValueError("worker evidence requires a wrapped pytest suite")
    envelopes = suite.findall("properties")
    if len(envelopes) != 1:
        raise ValueError("worker evidence requires one provenance envelope")
    cases: dict[str, ET.Element] = {}
    snapshot = _validate_junit_suite(
        path,
        suite,
        root,
        required,
        require_clean=False,
        require_acceptance=provenance_mode == "acceptance",
        require_acceptance_verified=False,
        case_elements=cases,
        verified_source=verified_source,
    )
    if (
        snapshot.execution_mode != execution_mode
        or snapshot.provenance_mode != provenance_mode
    ):
        raise ValueError("worker execution mode differs from the release plan")
    if cases.keys() != set(required):
        raise ValueError("worker results differ from their exact release partition")
    return envelopes[0], cases


def _validate_junit_suite(
    path: Path,
    suite: ET.Element,
    root: Path,
    required: tuple[str, ...] | None,
    *,
    require_clean: bool,
    require_acceptance: bool,
    require_acceptance_verified: bool | None,
    case_elements: dict[str, ET.Element] | None = None,
    verified_source: GitSource | None = None,
) -> _EvidenceSnapshot:
    # An entirely skipped selection may never enter the session evidence
    # fixture. Report the JUnit outcomes before checking provenance for reuse.
    errors, failures, skipped = (
        int(suite.get(key, "0")) for key in ("errors", "failures", "skipped")
    )
    if errors or failures or skipped:
        raise ValueError(
            f"test evidence contains {failures} failures, {errors} errors and {skipped} skips"
        )
    properties: dict[str, str] = {}
    for prop in suite.findall("./properties/property"):
        key = prop.get("name", "")
        if key in properties:
            raise ValueError("duplicate evidence property")
        properties[key] = prop.get("value", "")
    live = git_source(root)
    if verified_source is not None:
        from devtools.checks.shard_reuse_inputs import matches_original_tree

        if (
            live.dirty
            or verified_source.dirty
            or (
                live.tree != verified_source.tree
                and not matches_original_tree(
                    root, verified_source.commit, verified_source.tree
                )
            )
            or live.object_format != verified_source.object_format
        ):
            raise ValueError("historical source tree differs")
        live = verified_source
    before = (
        properties.get(GIT_COMMIT_BEFORE),
        properties.get(GIT_TREE_BEFORE),
        properties.get(GIT_OBJECT_FORMAT_BEFORE),
        properties.get(GIT_DIRTY_BEFORE),
    )
    after = (
        properties.get(GIT_COMMIT_AFTER),
        properties.get(GIT_TREE_AFTER),
        properties.get(GIT_OBJECT_FORMAT_AFTER),
        properties.get(GIT_DIRTY_AFTER),
    )
    live_revision = (live.commit, live.tree, live.object_format)
    before_revision = before[:3]
    after_revision = after[:3]
    mode = properties.get(PROVENANCE_MODE)
    must_be_clean = require_clean or require_acceptance or mode == "acceptance"
    if (
        (must_be_clean and (live.dirty or before[3] != "false" or after[3] != "false"))
        or mode not in {"development", "acceptance"}
        or (require_acceptance and mode != "acceptance")
        or before_revision != live_revision
        or after_revision != live_revision
    ):
        raise ValueError("test evidence is dirty, stale, or changed during execution")
    manifest_value: object = json.loads(properties.get(MANIFEST, "null"))
    manifest = _string_list(manifest_value)
    if manifest is None:
        raise ValueError("test evidence has no complete unique collection manifest")
    if not manifest or len(set(manifest)) != len(manifest):
        raise ValueError("test evidence has no complete unique collection manifest")
    host = host_platform()
    if properties.get(HOST_CAPABILITIES) != host.manifest() or not all(
        host.eligible(node) for node in manifest
    ):
        raise ValueError("test evidence has missing or incompatible host capabilities")
    tests: dict[str, float] = {}
    for case in suite.findall("testcase"):
        if any(case.find(tag) is not None for tag in ("failure", "error", "skipped")):
            raise ValueError("test evidence contains an unsuccessful test case")
        names = [
            prop.get("value", "")
            for prop in case.findall("./properties/property")
            if prop.get("name") == NODE_ID
        ]
        if len(names) != 1 or not names[0] or names[0] in tests:
            raise ValueError("test evidence has a missing or duplicate scoped node ID")
        duration = float(case.get("time", "0"))
        if not 0 <= duration < float("inf"):
            raise ValueError("test evidence has invalid duration")
        node = names[0]
        tests[node] = duration
        if case_elements is not None:
            case_elements[node] = case
    if len(tests) != int(suite.get("tests", "-1")) or set(manifest) != set(tests):
        raise ValueError("test results do not cover their complete collection manifest")
    expected_nodes = tuple(manifest) if required is None else required
    if not expected_nodes or any(node not in tests for node in expected_nodes):
        raise ValueError("test evidence is missing required regression nodes")
    verify_acceptance = (
        (require_acceptance or mode == "acceptance")
        if require_acceptance_verified is None
        else require_acceptance_verified
    )
    if verify_acceptance:
        if mode != "acceptance":
            raise ValueError("reusable evidence requires acceptance provenance")
        _validate_acceptance_manifest(path, live, properties.get(EXECUTION_MODE))
    assert mode is not None
    return _EvidenceSnapshot(
        durations=tuple(tests.items()),
        source=live,
        provenance_mode=mode,
        execution_mode=properties.get(EXECUTION_MODE),
        suite_time=suite.get("time"),
    )


def _validate_acceptance_manifest(
    path: Path, source: GitSource, execution_mode: str | None
) -> None:
    """Bind reusable JUnit to its completed, verified run manifest."""
    manifest_path = path.parent / "manifest.json"
    try:
        manifest_value: object = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ValueError("reusable evidence has no readable run manifest") from error
    manifest = string_keyed_mapping(manifest_value)
    if manifest is None:
        raise ValueError("run manifest must contain a JSON object")
    if (
        manifest.get("evidence_mode") != "acceptance"
        or manifest.get("outcome") != "completed"
        or manifest.get("acceptance_verified") is not True
        or manifest.get("cacheable") is not True
        or manifest.get("reusable") is not True
    ):
        raise ValueError("run manifest has not verified acceptance completion")
    before = string_keyed_mapping(manifest.get("git_source_before"))
    after = string_keyed_mapping(manifest.get("git_source_after"))
    expected = source.as_dict()
    if (
        before is None
        or after is None
        or before != after
        or before != expected
        or before.get("git_dirty") is not False
    ):
        raise ValueError("run manifest Git source is not clean and current")
    validate_worker_guards(path, expected, execution_mode, manifest.get("steps"))


def validate_worker_guards(
    path: Path,
    expected: Mapping[str, object],
    execution_mode: str | None,
    raw_steps: object,
) -> None:
    """Check promotion, guard, and result binding without granting lane authority."""
    expected_xml = str(path.resolve())
    steps = _json_object_list(raw_steps)
    if steps is None:
        raise ValueError("run manifest does not bind this JUnit selection")
    guards = [
        step for step in steps if _step_runs_command(step, f"--junitxml={expected_xml}")
    ]
    if not guards:
        from devtools.checks.artifact_promotion import verify_promoted_artifact

        promotions = [
            step
            for step in steps
            if step.get("name") == f"{path.stem}-promotion"
            and step.get("outcome") == "verified"
        ]
        if len(promotions) != 1:
            raise ValueError("run manifest has no unique JUnit promotion")
        promotion = promotions[0]
        scratch = promotion.get("scratch_root")
        artifacts = _json_object_list(promotion.get("artifacts"))
        command = promotion.get("command")
        if (
            type(scratch) is not str
            or not Path(scratch).is_absolute()
            or artifacts is None
            or promotion.get("source") != expected
        ):
            raise ValueError("invalid JUnit promotion origin")
        names = [item.get("path") for item in artifacts]
        required = (
            path.name,
            f"{path.stem}-request.json",
            f"{path.stem}-workers/summary.json",
        )
        if any(names.count(name) != 1 for name in required):
            raise ValueError("JUnit promotion is missing required artifacts")
        for name in required:
            row = next(item for item in artifacts if item.get("path") == name)
            digest = row.get("sha256")
            if not isinstance(digest, str):
                raise ValueError("JUnit promotion has no artifact digest")
            verify_promoted_artifact(path.parent, name, digest)
        scratch_xml = str(Path(scratch) / path.name)
        scratch_request = str(Path(scratch) / f"{path.stem}-request.json")
        guards = [
            step
            for step in steps
            if step is not promotion
            and step.get("command") == command
            and _step_runs_command(step, f"--junitxml={scratch_xml}")
            and _step_runs_command(step, scratch_request)
        ]
    if not guards:
        raise ValueError("run manifest does not bind this JUnit selection")
    if execution_mode in (PLAN_FULL, PLAN_SELECTED):
        if len(guards) != 1:
            raise ValueError("run manifest requires one aggregate worker guard")
        guard = guards[0]
        if (
            guard.get("outcome") != "completed"
            or guard.get("process_outcome") != "completed"
            or guard.get("child_returncode") != 0
            or guard.get("cleanup_confirmed") is not True
            or guard.get("git_source_before") != expected
            or guard.get("git_source_after") != expected
            or not _step_runs_command(guard, "--worker-plan")
        ):
            raise ValueError("run manifest has an unsuccessful aggregate worker guard")
        limits = (
            ("timeout_seconds", PYTHON_SUITE_SECONDS),
            ("memory_limit_bytes", PYTHON_MEMORY_BYTES),
        )
        for field, maximum in limits:
            value = guard.get(field)
            if (
                isinstance(value, bool)
                or not isinstance(value, (int, float))
                or not 0 < value <= maximum
            ):
                raise ValueError("run manifest has an invalid aggregate worker budget")
        expected_summary = path.parent / f"{path.stem}-workers" / "summary.json"
        junit_digest, summary_digest = file_sha256(path), file_sha256(expected_summary)
        verified = [
            detail
            for step in steps
            if step.get("name") == f"{path.stem}-evidence"
            and step.get("outcome") == "validated"
            and (detail := string_keyed_mapping(step.get("detail"))) is not None
            and detail.get("junit_sha256") == junit_digest
            and detail.get("summary_sha256") == summary_digest
            and detail.get("execution_mode") == execution_mode
        ]
        if len(verified) != 1:
            raise ValueError("run manifest has no verified merged worker evidence")


def validate_parallel_release(
    path: Path,
    root: Path,
    *,
    full: bool = True,
    require_acceptance: bool = False,
    require_acceptance_verified: bool | None = None,
) -> dict[str, object]:
    """Bind a successful worker plan to its exact collection and Git source."""
    from devtools.checks.pytest_plan import partition_nodes, read_nodes, shard_evidence
    from devtools.checks.pytest_weights import read_weights
    from devtools.checks.release_workers import MAX_WORKERS
    from devtools.checks.worktree_evidence import dirty_source_digest

    snapshot = _validate_evidence_snapshot(
        path,
        root,
        None,
        require_clean=require_acceptance,
        require_acceptance=require_acceptance,
        require_acceptance_verified=require_acceptance_verified,
    )
    mode = PLAN_FULL if full else PLAN_SELECTED
    if snapshot.execution_mode != mode:
        raise ValueError("worker plan execution mode does not match the requested gate")
    directory = path.parent / f"{path.stem}-workers"
    summary_path = directory / "summary.json"
    summary = string_keyed_mapping(json.loads(summary_path.read_text(encoding="utf-8")))
    if summary is None:
        raise ValueError("worker plan has no completion summary")
    collection = directory / "collection" / "nodes.json"
    nodes = read_nodes(collection)
    if tuple(node for node, _ in nodes) != tuple(
        node for node, _ in snapshot.durations
    ):
        raise ValueError("merged JUnit does not match the authoritative collection")
    workers = summary.get("workers")
    if type(workers) is not int or not 1 <= workers <= MAX_WORKERS:
        raise ValueError("worker plan has an invalid worker count")
    weights_path = directory / "weights.json"
    weights = read_weights(weights_path)
    if not weights.keys() <= {node for node, _ in nodes}:
        raise ValueError("scheduling weights include nodes outside the collection")
    shards = partition_nodes(nodes, workers, weights)
    expected_shards = [shard_evidence(directory, path.stem, shard) for shard in shards]
    outcomes = directory / "outcomes.json"
    results = _json_object_list(json.loads(outcomes.read_text(encoding="utf-8")))
    if results is None or tuple(
        (row.get("name"), row.get("returncode")) for row in results
    ) != tuple((shard.name, 0) for shard in shards):
        raise ValueError("worker plan has missing or unsuccessful process outcomes")
    if "worker_log_schema" in summary:
        if (
            type(summary["worker_log_schema"]) is not int
            or summary["worker_log_schema"] != 1
        ):
            raise ValueError("worker plan log schema is invalid")
        from devtools.checks.guard_output import worker_log_artifacts

        worker_log_artifacts(directory, collection=True)
    if (
        summary.get("execution_mode") != mode
        or summary.get("source") != snapshot.source.as_dict()
        or summary.get("dirty_source_sha256")
        != dirty_source_digest(root, snapshot.source)
        or summary.get("provenance_mode") != snapshot.provenance_mode
        or summary.get("tests") != len(nodes)
        or summary.get("shards") != expected_shards
        or summary.get("collection_sha256") != file_sha256(collection)
        or summary.get("outcomes_sha256") != file_sha256(outcomes)
        or summary.get("weights_sha256") != file_sha256(weights_path)
        or summary.get("junit_sha256") != file_sha256(path)
        or (
            full
            and (
                path.name != "all.xml"
                or summary.get("selectors") != ["tests"]
                or summary.get("mark") != RELEASE_MARK
            )
        )
    ):
        raise ValueError(
            "worker plan completion summary differs from executed evidence"
        )
    for shard in shards:
        if read_nodes(directory / shard.name / "selection.json") != shard.nodes:
            raise ValueError("worker plan selection differs from its partition")
    if snapshot.suite_time is None:
        raise ValueError("worker plan has no complete execution time")
    elapsed = float(snapshot.suite_time)
    if not 0 <= elapsed < PYTHON_SUITE_SECONDS:
        raise ValueError("worker plan exceeds the existing suite deadline")
    return {
        **summary,
        "wall_seconds": elapsed,
        "summary_sha256": file_sha256(summary_path),
    }


def validate_serial_release(
    path: Path,
    root: Path,
    required: tuple[str, ...] | None = None,
    *,
    require_clean: bool = True,
    require_acceptance: bool = False,
    require_acceptance_verified: bool | None = None,
) -> dict[str, object]:
    """Assess the unfiltered serial release run, independently of query metrics.

    ``required`` must come from unfiltered collection on the current tree.
    A passing targeted run remains reusable audit evidence, but is not a full
    release run. Missing execution metadata cannot imply serial execution.
    The unverified-acceptance override is only for that in-flight runner path.
    """
    snapshot = _validate_evidence_snapshot(
        path,
        root,
        required,
        require_clean=require_clean,
        require_acceptance=require_acceptance,
        require_acceptance_verified=require_acceptance_verified,
    )
    durations = dict(snapshot.durations)
    if required is not None and set(durations) != set(required):
        raise ValueError("serial release requires the exact unfiltered test manifest")
    if snapshot.execution_mode != "serial-unfiltered":
        raise ValueError("serial release requires recorded unfiltered serial execution")
    raw_time = snapshot.suite_time
    if raw_time is None:
        raise ValueError("serial release has no complete-suite duration")
    suite_seconds = float(raw_time)
    if not 0 <= suite_seconds < float("inf"):
        raise ValueError("serial release has invalid complete-suite duration")
    slowest = sorted(durations.items(), key=lambda item: (-item[1], item[0]))[:20]
    source = snapshot.source
    acceptance = snapshot.provenance_mode == "acceptance"
    acceptance_verified = acceptance and require_acceptance_verified is not False
    return {
        **source.as_dict(),
        "provenance_mode": snapshot.provenance_mode,
        "acceptance_verified": acceptance_verified,
        "cacheable": acceptance_verified and not source.dirty,
        "reusable": acceptance_verified and not source.dirty,
        "execution_mode": "serial-unfiltered",
        "test_count": len(durations),
        "complete_suite_seconds": suite_seconds,
        "serial_ceiling_seconds": PYTHON_SUITE_SECONDS,
        "serial_time_gate_passed": suite_seconds < PYTHON_SUITE_SECONDS,
        "slowest_testcase": {"nodeid": slowest[0][0], "seconds": slowest[0][1]},
        "slowest_20_seconds": sum(seconds for _, seconds in slowest),
        "slowest_20": [
            {"nodeid": node, "seconds": seconds} for node, seconds in slowest
        ],
    }


def main() -> int:
    """Validate an existing run; never execute or warm its test runtimes."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("junit", type=Path)
    parser.add_argument("--serial-baseline", action="store_true")
    options = parser.parse_args()
    root = repository_root()
    if options.serial_baseline:
        report = validate_serial_release(options.junit, root, require_acceptance=True)
        print(json.dumps(report, indent=2))
        return 0 if report["serial_time_gate_passed"] else 1
    report = validate_parallel_release(options.junit, root, require_acceptance=True)
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

"""Check the guarded worker plan and its exact evidence contract."""

from __future__ import annotations

import hashlib
import json
import os
import sys
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import (
    process_guard,
    pytest_partition,
    pytest_plan,
    release_workers,
)
from devtools.checks.process_guard import MEMORY_BUDGET_ENV
from devtools.checks.pytest_commands import RELEASE_MARK
from devtools.checks.pytest_partition import assignment_key
from devtools.checks.pytest_weights import load_weights
from devtools.checks.test_run_evidence import (
    EXECUTION_MODE,
    PLAN_FULL,
    file_sha256,
    validate_parallel_release,
    validate_serial_release,
)
from devtools.checks.validation_policy import PYTHON_MEMORY_BYTES
from devtools.git_source import git_source
from tests.support.release_evidence import EvidenceReport, save

pytestmark = pytest.mark.serial

_GUARD_CHILD = str(
    Path(__file__).resolve().parents[1] / "support/subprocess_probes/guard_child.py"
)


class _PartitionItem:
    def __init__(self, nodeid: str, marked: bool) -> None:
        self.nodeid = nodeid
        self.marked = marked

    def get_closest_marker(self, name: str) -> object | None:
        assert name == "serial"
        return object() if self.marked else None


def test_serial_partition_requires_mark_or_process_guard_prefix() -> None:
    def item(node: str, marked: bool) -> pytest.Item:
        return cast(pytest.Item, _PartitionItem(node, marked))

    assert pytest_partition.takes_serial_lane(
        item("tests/repository/test_process_guard_future.py::test_one", False)
    )
    assert pytest_partition.takes_serial_lane(item("tests/any.py::test_one", True))
    assert not pytest_partition.takes_serial_lane(
        item("tests/performance/test_cli_startup.py::test_one", False)
    )


def test_worker_refuses_changed_serial_mark(monkeypatch: pytest.MonkeyPatch) -> None:
    node = "tests/any.py::test_one"

    class Config:
        def getoption(self, option: str) -> Path | None:
            return (
                Path("selection.json")
                if option == pytest_partition.SHARD_OPTION
                else None
            )

    class Session:
        config = Config()
        items = [cast(pytest.Item, _PartitionItem(node, False))]

    def selection(_path: Path) -> tuple[tuple[str, bool], ...]:
        return ((node, True),)

    monkeypatch.setattr(pytest_plan, "read_nodes", selection)
    with pytest.raises(pytest.UsageError, match="worker lane differs"):
        pytest_partition.pytest_collection_finish(cast(pytest.Session, Session()))


def test_partition_keeps_files_and_serial_order() -> None:
    nodes = (
        ("tests/test_a.py::test_one", False),
        ("tests/repository/test_x.py::test_first", True),
        ("tests/test_b.py::test_repeated", False),
        ("tests/test_a.py::test_two[0]", False),
        ("tests/repository/test_x.py::test_second", True),
    )
    first, second, serial = pytest_plan.partition_nodes(nodes, 2)
    assert first.nodes == (nodes[0], nodes[3])
    assert second.nodes == (nodes[2],)
    assert serial.nodes == (nodes[1], nodes[4])
    assert [first.mode, second.mode, serial.mode] == [
        pytest_plan.PARALLEL_SHARD,
        pytest_plan.PARALLEL_SHARD,
        pytest_plan.SERIAL_SHARD,
    ]


def test_audited_exhaustive_cases_are_distributed_without_changing_ids() -> None:
    path = "tests/validation/proofs/test_block_power.py"
    left = (f"{path}::test_case[3-8-True]", False)
    right = (f"{path}::test_case[5-4-True]", False)
    workers = pytest_plan.partition_nodes((left, right), 2)
    assert tuple(worker.nodes for worker in workers) == ((left,), (right,))


def test_cold_installed_band_modes_can_run_in_different_workers() -> None:
    path = "tests/validation/reversal/test_parent_relative_installed.py"
    nodes = tuple(
        (f"{path}::test_installed_hermite_cli[{mode}]", False)
        for mode in ("native", "pure")
    )
    shards = pytest_plan.partition_nodes(nodes, 2)
    assert tuple(shard.nodes for shard in shards) == tuple((node,) for node in nodes)


def test_c0_installed_modes_are_separate_without_splitting_other_cases() -> None:
    path = "tests/validation/reversal/test_installed_c0_pointed_aperture.py"
    nodes = tuple(
        (f"{path}::test_installed_c0_pointed_aperture[{mode}]", False)
        for mode in ("native", "pure")
    )
    assert all(assignment_key(node) == node for node, _ in nodes)
    assert assignment_key(f"{path}::test_other") == path
    shards = pytest_plan.partition_nodes(nodes, 2)
    assert tuple(shard.nodes for shard in shards) == tuple((node,) for node in nodes)


@pytest.mark.parametrize(
    ("path", "case"),
    (
        (
            "tests/validation/reversal/test_installed_double_packed_band.py",
            "test_installed_packed_suffix_band",
        ),
        (
            "tests/validation/reversal/test_installed_native_residual_conformance.py",
            "test_installed_joined_residuals_cover_all_odd_phases",
        ),
    ),
)
def test_independent_installed_reverse_cases_keep_other_cases_grouped(
    path: str, case: str
) -> None:
    nodes = tuple((f"{path}::{case}[{mode}]", False) for mode in ("native", "pure"))
    assert all(assignment_key(node) == node for node, _ in nodes)
    assert assignment_key(f"{path}::test_other") == path
    shards = pytest_plan.partition_nodes(nodes, 2)
    assert tuple(shard.nodes for shard in shards) == tuple((node,) for node in nodes)


def test_reverse_power_radices_are_independent_while_other_cases_share_a_file() -> None:
    path = "tests/arithmetic/fields/test_reverse_powered_term.py"
    original = (
        f"{path}::test_binary_powered_term_is_exact_across_small_radices_and_seeds",
        False,
    )
    base_three = (
        f"{path}::test_binary_powered_term_remaining_radices_and_seeds[3]",
        False,
    )
    unrelated = (
        f"{path}::test_huge_nth_term_construction_is_logarithmic_and_does_not_project",
        False,
    )
    other = (f"{path}::test_number_api_keeps_reverse_add_width_exact_and_lazy", False)
    assert assignment_key(original[0]) == original[0]
    assert assignment_key(base_three[0]) == base_three[0]
    assert assignment_key(unrelated[0]) == path
    assert assignment_key(other[0]) == path
    workers = pytest_plan.partition_nodes((original, base_three, unrelated, other), 3)
    assert {node for worker in workers for node, _ in worker.nodes} == {
        original[0],
        base_three[0],
        unrelated[0],
        other[0],
    }
    assert all(
        not {original[0], base_three[0]}.issubset({node for node, _ in worker.nodes})
        for worker in workers
    )


def test_production_proof_index_consumers_share_a_worker() -> None:
    nodes = (
        (
            "tests/repository/test_comma_release_owner.py::"
            "test_production_proof_index_summary_is_built_once_per_session",
            False,
        ),
        (
            "tests/repository/test_comma_release_owner.py::"
            "test_production_comma_release_uses_only_symbolic_authority",
            False,
        ),
        (
            "tests/repository/test_isabelle_proof_index.py::"
            "test_registered_proof_inventory_is_consistent",
            False,
        ),
        ("tests/repository/test_other.py::test_case", False),
    )
    synthetic = (
        "tests/repository/test_comma_release_owner.py::"
        "test_release_audit_follows_indirect_imports_and_renamed_ml_resources"
    )
    assert assignment_key(synthetic) == "tests/repository/test_comma_release_owner.py"
    assert (
        assignment_key(
            "tests/repository/test_isabelle_proof_index.py::"
            "test_index_accepts_unregistered_theory_reached_from_registered_root"
        )
        == "tests/repository/test_isabelle_proof_index.py"
    )
    workers = pytest_plan.partition_nodes(nodes, 2)
    assert any(worker.nodes == nodes[:3] for worker in workers)
    assert any(worker.nodes == nodes[3:] for worker in workers)


def test_phase_costs_balance_whole_files_and_preserve_lane_order() -> None:
    nodes = tuple((f"tests/test_{letter}.py::test_case", False) for letter in "abcdef")
    serial = ("tests/test_serial.py::test_case", True)
    nodes = (*(nodes[:3]), serial, *(nodes[3:]))
    costs = dict(
        zip(
            (node for node, row_serial in nodes if not row_serial),
            (50, 40, 2, 5, 2, 1),
            strict=True,
        )
    )
    unweighted = pytest_plan.partition_nodes(nodes, 2)
    first, second, ordered_serial = pytest_plan.partition_nodes(nodes, 2, costs)
    assert first.nodes == (nodes[0],)
    assert second.nodes == tuple(row for row in nodes[1:] if not row[1])
    assert ordered_serial.nodes == (serial,)
    assert (
        sum(costs[node] for node, _ in first.nodes)
        == sum(costs[node] for node, _ in second.nodes)
        == 50
    )
    assert (
        max(sum(costs[node] for node, _ in shard.nodes) for shard in unweighted[:2])
        == 54
    )


@pytest.mark.parametrize(
    ("lane", "worker"),
    (
        ("all-workers", "worker-1"),
        ("bounded", "worker-0001-attempt"),
        ("bounded", "serial-0002-attempt"),
    ),
)
def test_release_timing_history_prefers_full_collection_to_recent_focused_runs(
    tmp_path: Path,
    lane: str,
    worker: str,
) -> None:
    nodes = tuple(f"tests/test_{name}.py::test_case" for name in "abcde")
    release = tmp_path / "release"
    phases = release / lane / worker / "all.phases.jsonl"
    phases.parent.mkdir(parents=True)
    collection = release / lane / "collection"
    collection.mkdir()
    pytest_plan.write_json(collection / "nodes.json", [[node, False] for node in nodes])
    focused = tuple(tmp_path / f"focused-{index}" for index in range(4))
    for directory in focused:
        directory.mkdir()
    for index, directory in enumerate((release, *focused)):
        manifest = directory / "manifest.json"
        pytest_plan.write_json(
            manifest,
            {
                "git_identity_unchanged": True,
                "git_source_before": {"git_commit": directory.name},
            },
        )
        os.utime(manifest, (100 + index, 100 + index))
        log = phases if directory == release else directory / "unit.phases.jsonl"
        observed = nodes if directory == release else (nodes[index - 1],)
        log.write_text(
            "".join(
                json.dumps({"nodeid": node, "phase": phase, "seconds": seconds}) + "\n"
                for node in observed
                for phase, seconds in (
                    ("setup", 0),
                    ("call", 10 if directory == release else 1),
                    ("teardown", 0),
                )
            )
        )

    current = tmp_path / "current"
    weights, sources = load_weights(current, set(nodes), (), prefer_release=True)
    assert weights == dict.fromkeys(nodes, 10_000_000)
    assert sources == [{"commit": "release", "path": str(release), "nodes": 5}]
    explicit, _ = load_weights(current, set(nodes), focused, prefer_release=True)
    assert explicit == dict.fromkeys(nodes[:-1], 1_000_000)


def test_reads_complete_guarded_phase_costs_and_an_interrupted_test(
    tmp_path: Path,
) -> None:
    prior = tmp_path / "prior"
    prior.mkdir()
    completed, interrupted = (
        "tests/test_a.py::test_completed",
        "tests/test_a.py::test_interrupted",
    )
    pytest_plan.write_json(
        prior / "manifest.json",
        {
            "git_identity_unchanged": True,
            "git_source_before": {"git_commit": "abc"},
        },
    )
    (prior / "unit.phases.jsonl").write_text(
        "".join(
            json.dumps({"nodeid": completed, "phase": phase, "seconds": seconds}) + "\n"
            for phase, seconds in (("setup", 0.5), ("call", 1.25), ("teardown", 0.25))
        )
        + json.dumps({"nodeid": interrupted, "phase": "setup", "seconds": 0.1})
        + "\n{"
    )
    selected = {completed, interrupted}
    weights, receipts = load_weights(tmp_path / "current", selected, ())
    assert weights == {completed: 2_000_000}
    assert receipts == [{"commit": "abc", "path": str(prior), "nodes": 1}]

    pytest_plan.write_json(
        prior / "unit.json",
        {
            "process_outcome": "test_timeout",
            "timeout_seconds": 60,
            "active_test_at_termination": {"nodeid": interrupted},
        },
    )
    weights, receipts = load_weights(tmp_path / "current", selected, (prior,))
    assert weights == {completed: 2_000_000, interrupted: 60_000_000}
    assert receipts[0]["nodes"] == 2


@pytest.mark.parametrize("mutation", (None, "lost", "duplicate", "skip", "truncated"))
def test_worker_requires_every_successful_phase_once(
    tmp_path: Path, mutation: str | None
) -> None:
    path = tmp_path / "test.phases.jsonl"
    node = "tests/test_a.py::test_a"
    rows: list[dict[str, object]] = [{"phase": "collection", "selected_items": 1}]
    rows.extend(
        {"nodeid": node, "phase": phase, "outcome": "passed"}
        for phase in ("setup", "call", "teardown")
    )
    rows.append({"status": "finished", "exitstatus": 0, "truncated": False})
    if mutation == "lost":
        del rows[2]
    elif mutation == "duplicate":
        rows.insert(3, rows[2].copy())
    elif mutation == "skip":
        rows[2]["outcome"] = "skipped"
    elif mutation == "truncated":
        rows[-1]["truncated"] = True
    path.write_text("".join(json.dumps(row) + "\n" for row in rows))
    if mutation is None:
        pytest_plan.validate_phases(path, (node,))
    else:
        with pytest.raises(ValueError, match="worker phase|unsuccessful"):
            pytest_plan.validate_phases(path, (node,))


def test_worker_cap_uses_cpu_and_shared_memory(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv(MEMORY_BUDGET_ENV, str(PYTHON_MEMORY_BYTES))
    monkeypatch.setattr(os, "cpu_count", lambda: 32)
    monkeypatch.setattr(release_workers, "_linux_limits", lambda: (3, 1024**3))
    assert release_workers.worker_limit(4) == 1
    assert release_workers.worker_limit(1) == 1
    with pytest.raises(ValueError, match="worker count"):
        release_workers.worker_limit(release_workers.MAX_WORKERS + 1)


def test_worker_outputs_and_temporary_directories_are_private(tmp_path: Path) -> None:
    command = (
        sys.executable,
        _GUARD_CHILD,
        "tmpdir",
    )
    jobs = tuple(
        release_workers.Job(
            tmp_path / f"test-{index}", (*command, str(index)), dict(os.environ)
        )
        for index in range(2)
    )
    with release_workers.worker_scratch(Path.cwd()) as scratch:
        root = Path(scratch)
        pool = release_workers.WorkerPool(root)
        result = pool.run(jobs, 2)
        assert not root.is_relative_to(Path.cwd())
        assert all((root / job.directory.name).is_dir() for job in jobs)
    assert not root.exists()
    assert [row.returncode for row in result] == [0, 1]
    for job in jobs:
        assert (job.directory / "stdout.log").read_text().strip() == str(
            root / job.directory.name
        )


def test_merged_release_is_bound_to_partition_results_and_guard(
    tmp_path: Path, report: EvidenceReport
) -> None:
    root, _, suite, nodes = report
    junit = tmp_path / "all.xml"
    suite.set("time", "10.0")
    properties = suite.find("properties")
    assert properties is not None
    import xml.etree.ElementTree as ET

    ET.SubElement(properties, "property", name=EXECUTION_MODE, value=PLAN_FULL)
    save(junit, suite)
    directory = tmp_path / "all-workers"
    collector = directory / "collection"
    collector.mkdir(parents=True)
    shard_directory = directory / "worker-1"
    shard_directory.mkdir()
    collected = tuple((node, False) for node in nodes)
    pytest_plan.write_json(collector / "nodes.json", collected)
    pytest_plan.write_json(directory / "weights.json", {})
    pytest_plan.write_json(shard_directory / "selection.json", collected)
    # The controller has already validated these artifacts before merging.
    empty = {
        "returncode": 0,
        "output_bytes": 0,
        "log_complete": True,
        "log_omitted": True,
        "log_sha256": hashlib.sha256(b"").hexdigest(),
    }
    pytest_plan.write_json(directory / "outcomes.json", [{"name": "worker-1", **empty}])
    pytest_plan.write_json(
        directory / "collection-outcome.json", {"name": "collection", **empty}
    )
    (shard_directory / "all.xml").write_text("validated shard")
    (shard_directory / "all.phases.jsonl").write_text("validated phases")
    source = git_source(root).as_dict()
    shard = pytest_plan.partition_nodes(collected, 1)[0]
    summary = {
        "execution_mode": PLAN_FULL,
        "worker_log_schema": 1,
        "provenance_mode": "acceptance",
        "source": source,
        "selectors": ["tests"],
        "mark": RELEASE_MARK,
        "workers": 1,
        "tests": len(nodes),
        "collection_sha256": file_sha256(collector / "nodes.json"),
        "outcomes_sha256": file_sha256(directory / "outcomes.json"),
        "weights_sha256": file_sha256(directory / "weights.json"),
        "junit_sha256": file_sha256(junit),
        "shards": [pytest_plan.shard_evidence(directory, "all", shard)],
    }
    summary_path = directory / "summary.json"
    pytest_plan.write_json(summary_path, summary)
    guard = {
        "name": "all",
        "command": [
            "python",
            "-m",
            "devtools.checks.release",
            "--worker-plan",
            "request.json",
            f"--junitxml={junit}",
        ],
        "outcome": "completed",
        "process_outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
        "timeout_seconds": 300,
        "memory_limit_bytes": PYTHON_MEMORY_BYTES,
        "git_source_before": source,
        "git_source_after": source,
    }
    sealed = {
        "name": "all-evidence",
        "outcome": "validated",
        "detail": {**summary, "summary_sha256": file_sha256(summary_path)},
    }
    manifest = tmp_path / "manifest.json"
    content = json.loads(manifest.read_text())

    def validate_sealed() -> None:
        content["steps"] = [guard, sealed]
        manifest.write_text(json.dumps(content))
        assert (
            validate_parallel_release(junit, root, require_acceptance=True)["tests"]
            == 2
        )

    validate_sealed()
    collection_receipt = directory / "collection-outcome.json"
    original_collection = collection_receipt.read_bytes()
    collection_receipt.unlink()
    with pytest.raises(FileNotFoundError):
        validate_sealed()
    collection_receipt.write_bytes(original_collection)
    validate_sealed()
    original_summary = summary_path.read_bytes()
    summary["mark"] = ""
    summary_path.write_text(json.dumps(summary))
    forged = {
        "name": "all-evidence",
        "outcome": "validated",
        "detail": {**summary, "summary_sha256": file_sha256(summary_path)},
    }
    content["steps"] = [guard, forged]
    manifest.write_text(json.dumps(content))
    with pytest.raises(ValueError, match="completion summary"):
        validate_parallel_release(junit, root, require_acceptance=True)
    summary_path.write_bytes(original_summary)
    validate_sealed()
    with pytest.raises(ValueError, match="unfiltered serial"):
        validate_serial_release(junit, root, require_acceptance=True)
    content["steps"] = [guard, guard, sealed]
    manifest.write_text(json.dumps(content))
    with pytest.raises(ValueError, match="one aggregate"):
        validate_parallel_release(junit, root, require_acceptance=True)
    content["steps"] = [guard, sealed]
    manifest.write_text(json.dumps(content))
    (shard_directory / "selection.json").write_text(json.dumps([collected[0]]))
    with pytest.raises(ValueError, match="selection differs"):
        validate_parallel_release(junit, root, require_acceptance=True)
    (shard_directory / "selection.json").write_text(json.dumps(collected))
    (directory / "outcomes.json").write_text('[{"name":"worker-1","returncode":1}]')
    with pytest.raises(ValueError, match="unsuccessful process"):
        validate_parallel_release(junit, root, require_acceptance=True)


def test_one_guard_measures_the_workers_together(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def memory(_pid: int) -> int:
        return 10

    def memory_reader() -> tuple[str, Callable[[int], int]]:
        return "fixture", memory

    monkeypatch.setattr(process_guard, "memory_reader", memory_reader)
    result = process_guard.run_guarded(
        (sys.executable, _GUARD_CHILD, "wait_children"),
        output=tmp_path / "aggregate.log",
        memory_bytes=25,
        timeout=5,
    )
    assert result.outcome == "memory_limit"
    assert result.sampled_peak_bytes == 30
    assert result.cleanup_confirmed


def test_symmetry_sweeps_split_without_splitting_unrelated_cases() -> None:
    path = "tests/arithmetic/formula/test_symmetry_frame.py"
    names = (
        "test_symmetry_projection_is_inversion_fixed_and_removes_even_edge_factor",
        "test_symmetry_projection_other_bases[7]",
        "test_one_step_reverse_add_is_exact_in_the_reversal_fixed_frame_randomized",
        "test_one_step_reverse_add_other_bases[16]",
    )
    nodes = tuple((f"{path}::{name}", False) for name in names)
    for node, _ in nodes:
        assert assignment_key(node) == node
    workers = pytest_plan.partition_nodes(nodes, len(nodes))
    assert {node for worker in workers for node, _ in worker.nodes} == {
        node for node, _ in nodes
    }
    assert all(len(worker.nodes) == 1 for worker in workers)
    assert (
        assignment_key(f"{path}::test_growth_is_only_a_two_sector_symmetry_action")
        == path
    )

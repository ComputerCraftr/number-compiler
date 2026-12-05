"""Audit evidence must prove current complete coverage without another orbit."""

from __future__ import annotations

import json
import shutil
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import TYPE_CHECKING
from unittest.mock import patch

import pytest

from devtools.checks.test_run_evidence import (
    EXECUTION_MODE,
    GIT_COMMIT_AFTER,
    GIT_COMMIT_BEFORE,
    GIT_DIRTY_AFTER,
    GIT_DIRTY_BEFORE,
    GIT_OBJECT_FORMAT_AFTER,
    GIT_OBJECT_FORMAT_BEFORE,
    GIT_TREE_AFTER,
    GIT_TREE_BEFORE,
    MANIFEST,
    NODE_ID,
    PROVENANCE_MODE,
    classify_execution_mode,
    validate_evidence,
    validate_serial_release,
    validate_worker_junit,
)
from devtools.git_source import git_source
from tests.support.git_repositories import commit_fixture, git

if TYPE_CHECKING:
    import pathlib
    import xml.etree.ElementTree

    EvidenceReport = tuple[Path, Path, ET.Element[str], tuple[str, str]]


@pytest.fixture(scope="module")
def evidence_template(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Create a committed fixture copied independently for each evidence test."""
    root = tmp_path_factory.mktemp("evidence-source")
    (root / "src").mkdir()
    (root / "pyproject.toml").write_text("[project]\nname='fixture'\n")
    (root / "src" / "a.py").write_text("value = 1\n")
    commit_fixture(root)
    return root


@pytest.fixture
def report(
    tmp_path: Path,
    evidence_template: Path,
) -> EvidenceReport:
    root = tmp_path / "tree"
    shutil.copytree(evidence_template, root)
    source = git_source(root)
    nodes = ("tests/test_a.py::test_a", "tests/test_a.py::test_b[0]")
    suite = ET.Element("testsuite", tests="2", failures="0", errors="0", skipped="0")
    properties = ET.SubElement(suite, "properties")
    for name, value in (
        (GIT_COMMIT_BEFORE, source.commit),
        (GIT_COMMIT_AFTER, source.commit),
        (GIT_TREE_BEFORE, source.tree),
        (GIT_TREE_AFTER, source.tree),
        (GIT_OBJECT_FORMAT_BEFORE, source.object_format),
        (GIT_OBJECT_FORMAT_AFTER, source.object_format),
        (GIT_DIRTY_BEFORE, "false"),
        (GIT_DIRTY_AFTER, "false"),
        (PROVENANCE_MODE, "acceptance"),
        (MANIFEST, json.dumps(nodes)),
    ):
        ET.SubElement(properties, "property", name=name, value=value)
    for node in nodes:
        case = ET.SubElement(suite, "testcase", time="0.5")
        props = ET.SubElement(case, "properties")
        ET.SubElement(props, "property", name=NODE_ID, value=node)
    path = tmp_path / "run.xml"
    _write_run_manifest(path, source.as_dict(), verified=True)
    return root, path, suite, nodes


def _write_run_manifest(
    path: Path, source: dict[str, str | bool], *, verified: bool
) -> None:
    (path.parent / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": 2,
                "evidence_mode": "acceptance",
                "outcome": "completed",
                "acceptance_verified": verified,
                "cacheable": verified,
                "reusable": verified,
                "git_source_before": source,
                "git_source_after": source,
                "steps": [
                    {
                        "command": [
                            "python",
                            "-m",
                            "pytest",
                            f"--junitxml={path.resolve()}",
                        ]
                    }
                ],
            }
        )
    )


def save(path: pathlib.Path, suite: xml.etree.ElementTree.Element[str]) -> None:
    ET.ElementTree(suite).write(path)


def test_evidence_checkouts_keep_git_state_and_worktrees_independent(
    tmp_path: Path, evidence_template: Path
) -> None:
    first, second = tmp_path / "first", tmp_path / "second"
    shutil.copytree(evidence_template, first)
    shutil.copytree(evidence_template, second)
    original = git_source(evidence_template)
    assert git_source(first) == git_source(second) == original
    (first / "src" / "a.py").write_text("value = 2\n")
    assert git_source(first).dirty
    assert git_source(second) == git_source(evidence_template) == original
    git(first, "add", "src/a.py")
    git(
        first,
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.invalid",
        "commit",
        "-qm",
        "separate fixture",
    )
    assert git_source(first).commit != original.commit
    assert git_source(second) == git_source(evidence_template) == original


def test_complete_frozen_evidence_is_reusable_without_warming_an_engine(
    report: EvidenceReport,
) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    assert validate_evidence(path, root, nodes) == dict.fromkeys(nodes, 0.5)
    assert validate_evidence(path, root) == dict.fromkeys(nodes, 0.5)


def test_worker_junit_returns_the_validated_cases_from_one_read(
    report: EvidenceReport,
) -> None:
    root, path, suite, nodes = report
    envelope = _required(suite, "properties")
    ET.SubElement(envelope, "property", name=EXECUTION_MODE, value="parallel-worker")
    first = _required(suite, "testcase")
    ET.SubElement(first, "system-out").text = "retained test output"
    wrapper = ET.Element("testsuites")
    wrapper.append(suite)
    save(path, wrapper)
    with patch.object(ET, "parse", wraps=ET.parse) as parse:
        properties, cases = validate_worker_junit(
            path,
            root,
            nodes,
            execution_mode="parallel-worker",
            provenance_mode="acceptance",
        )
    parse.assert_called_once_with(path)
    assert ET.tostring(properties) == ET.tostring(envelope)
    assert tuple(cases) == nodes
    assert ET.tostring(cases[nodes[0]]) == ET.tostring(first)


@pytest.mark.parametrize("mutation", ("duplicate", "split", "wrong-mode", "extra-case"))
def test_worker_junit_rejects_unbound_worker_evidence(
    report: EvidenceReport, mutation: str
) -> None:
    root, path, suite, nodes = report
    envelope = _required(suite, "properties")
    ET.SubElement(envelope, "property", name=EXECUTION_MODE, value="parallel-worker")
    required: tuple[str, ...] = nodes
    if mutation == "duplicate":
        ET.SubElement(
            envelope, "property", name=EXECUTION_MODE, value="serial-unfiltered"
        )
        message = "duplicate evidence property"
    elif mutation == "split":
        ET.SubElement(suite, "properties")
        message = "one provenance envelope"
    elif mutation == "wrong-mode":
        mode = envelope.find(f"./property[@name='{EXECUTION_MODE}']")
        assert mode is not None
        mode.set("value", "serial-unfiltered")
        message = "worker execution mode"
    else:
        required = (nodes[0],)
        message = "exact release partition"
    wrapper = ET.Element("testsuites")
    wrapper.append(suite)
    save(path, wrapper)
    with pytest.raises(ValueError, match=message):
        validate_worker_junit(
            path,
            root,
            required,
            execution_mode="parallel-worker",
            provenance_mode="acceptance",
        )


def test_setup_only_skips_are_reported_before_missing_provenance(
    report: EvidenceReport,
) -> None:
    root, path, suite, nodes = report
    suite.remove(_required(suite, "properties"))
    suite.set("skipped", "2")
    for case in suite.findall("testcase"):
        ET.SubElement(case, "skipped", message="optional native extension unavailable")
    save(path, suite)
    with pytest.raises(ValueError, match=r"0 failures, 0 errors and 2 skips"):
        validate_evidence(path, root, nodes)


@pytest.mark.parametrize("verified", [False, True])
def test_reusable_acceptance_junit_requires_verified_sibling_manifest(
    report: EvidenceReport, verified: bool
) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    source = git_source(root)
    _write_run_manifest(path, source.as_dict(), verified=verified)
    if verified:
        assert validate_evidence(path, root, nodes, require_acceptance=True)
    else:
        with pytest.raises(ValueError, match="not verified"):
            validate_evidence(path, root, nodes, require_acceptance=True)


def test_acceptance_mode_requires_manifest_by_default(report: EvidenceReport) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    (path.parent / "manifest.json").unlink()
    with pytest.raises(ValueError, match="no readable run manifest"):
        validate_evidence(path, root, nodes)


def test_inflight_acceptance_is_explicitly_nonreusable(report: EvidenceReport) -> None:
    root, path, suite, nodes = report
    suite.set("time", "1.0")
    ET.SubElement(
        _required(suite, "properties"),
        "property",
        name=EXECUTION_MODE,
        value="serial-unfiltered",
    )
    save(path, suite)
    (path.parent / "manifest.json").unlink()
    report_data = validate_serial_release(
        path,
        root,
        nodes,
        require_acceptance=True,
        require_acceptance_verified=False,
    )
    assert report_data["acceptance_verified"] is False
    assert report_data["cacheable"] is False
    assert report_data["reusable"] is False


@pytest.mark.parametrize(
    "mutation",
    (
        "source",
        "during",
        "missing_manifest",
        "manifest_omission",
        "missing_case",
        "missing_nodeid",
        "duplicate",
        "skip",
        "failure",
        "error",
        "count",
    ),
)
def test_missing_stale_or_unsuccessful_evidence_cannot_pass(
    report: EvidenceReport, mutation: str
) -> None:
    root, path, suite, nodes = report
    if mutation == "source":
        (root / "src" / "a.py").write_text("value = 2\n")
    elif mutation == "during":
        _required(suite, './properties/property[@name="' + GIT_TREE_AFTER + '"]').set(
            "value", "stale"
        )
    elif mutation == "missing_manifest":
        props = _required(suite, "properties")
        assert props is not None
        props.remove(_required(props, 'property[@name="' + MANIFEST + '"]'))
    elif mutation == "manifest_omission":
        _required(suite, './properties/property[@name="' + MANIFEST + '"]').set(
            "value", json.dumps(nodes[:1])
        )
    elif mutation == "missing_case":
        suite.remove(suite.findall("testcase")[1])
    elif mutation == "missing_nodeid":
        case = _required(suite, "testcase")
        assert case is not None
        case.remove(_required(case, "properties"))
    elif mutation == "duplicate":
        _required(suite.findall("testcase")[1], "./properties/property").set(
            "value", nodes[0]
        )
    elif mutation in ("skip", "failure", "error"):
        ET.SubElement(
            _required(suite, "testcase"), "skipped" if mutation == "skip" else mutation
        )
    else:
        suite.set("tests", "3")
    save(path, suite)
    with pytest.raises(ValueError):
        validate_evidence(path, root, nodes)


def test_passing_subrun_cannot_claim_an_unexecuted_required_case(
    report: EvidenceReport,
) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    with pytest.raises(ValueError, match="missing required"):
        validate_evidence(path, root, nodes + ("tests/test_new.py::test_new",))


@pytest.mark.parametrize(
    "manifest",
    (
        "pyproject.toml",
        "src/number_compiler/__init__.py",
        "devtools/checks/package_contracts.py",
        "devtools/experiments/power_numbers/special_successor_generators.py",
    ),
)
def test_package_contract_changes_invalidate_passing_evidence(
    report: EvidenceReport, manifest: str
) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    target = root / manifest
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("changed package contract\n")
    with pytest.raises(ValueError, match="dirty|stale"):
        validate_evidence(path, root, nodes)


def test_serial_release_rejects_duplicate_execution_mode(
    report: EvidenceReport,
) -> None:
    root, path, suite, nodes = report
    suite.set("time", "1.0")
    properties = _required(suite, "properties")
    for mode in ("parallel", "serial-unfiltered"):
        ET.SubElement(properties, "property", name=EXECUTION_MODE, value=mode)
    save(path, suite)
    with pytest.raises(ValueError, match="duplicate evidence property"):
        validate_serial_release(path, root, nodes)


@pytest.mark.parametrize(
    "seconds,passed", [("299.99", True), ("300", False), ("377.85", False)]
)
def test_serial_release_reports_actual_suite_time_and_strict_ceiling(
    report: EvidenceReport, seconds: str, passed: bool
) -> None:
    root, path, suite, nodes = report
    suite.set("time", seconds)
    ET.SubElement(
        _required(suite, "properties"),
        "property",
        name=EXECUTION_MODE,
        value="serial-unfiltered",
    )
    save(path, suite)
    with patch.object(ET, "parse", wraps=ET.parse) as parse:
        result = validate_serial_release(path, root, nodes)
    assert parse.call_count == 1
    assert result["serial_time_gate_passed"] is passed
    assert result["complete_suite_seconds"] == float(seconds)
    assert result["slowest_20_seconds"] == 1.0
    assert result["slowest_testcase"] == {"nodeid": nodes[0], "seconds": 0.5}


@pytest.mark.parametrize(
    "mode", [None, "parallel", "serial-selected", "serial-unit", "serial-validation"]
)
def test_release_cannot_infer_unfiltered_serial_execution(
    report: EvidenceReport, mode: None | str
) -> None:
    root, path, suite, nodes = report
    suite.set("time", "1.0")
    if mode is not None:
        ET.SubElement(
            _required(suite, "properties"), "property", name=EXECUTION_MODE, value=mode
        )
    save(path, suite)
    with pytest.raises(ValueError, match="recorded unfiltered serial"):
        validate_serial_release(path, root, nodes)


@pytest.mark.parametrize(
    ("mark_expression", "collection_args", "mode"),
    (
        ("not validation", (), "serial-unit"),
        ("not validation", ("tests",), "serial-unit"),
        ("validation", (), "serial-validation"),
        ("", ("tests",), "serial-unfiltered"),
        ("validation and proof", (), "serial-selected"),
        ("not validation", ("tests/api",), "serial-selected"),
        ("", ("tests/test_api.py::test_one",), "serial-selected"),
    ),
)
def test_execution_mode_distinguishes_partitions_from_complete_and_targeted_runs(
    mark_expression: str, collection_args: tuple[str, ...], mode: str
) -> None:
    assert (
        classify_execution_mode(
            parallel=False,
            keyword="",
            mark_expression=mark_expression,
            deselected=False,
            last_failed=False,
            collection_args=collection_args,
        )
        == mode
    )


def test_execution_mode_selection_and_parallelism_fail_closed() -> None:
    assert (
        classify_execution_mode(
            parallel=True,
            keyword="",
            mark_expression="",
            deselected=False,
            last_failed=False,
            collection_args=("tests",),
        )
        == "parallel"
    )
    assert (
        classify_execution_mode(
            parallel=False,
            keyword="one",
            mark_expression="",
            deselected=False,
            last_failed=False,
            collection_args=("tests",),
        )
        == "serial-selected"
    )
    assert (
        classify_execution_mode(
            parallel=False,
            keyword="",
            mark_expression="",
            deselected=False,
            last_failed=True,
            collection_args=("tests",),
        )
        == "serial-selected"
    )


@pytest.mark.parametrize("seconds", [None, "nan", "inf", "-1"])
def test_release_rejects_missing_or_invalid_suite_time(
    report: EvidenceReport, seconds: None | str
) -> None:
    root, path, suite, nodes = report
    if seconds is not None:
        suite.set("time", seconds)
    ET.SubElement(
        _required(suite, "properties"),
        "property",
        name=EXECUTION_MODE,
        value="serial-unfiltered",
    )
    save(path, suite)
    with pytest.raises(ValueError, match="duration"):
        validate_serial_release(path, root, nodes)


def test_release_manifest_must_equal_full_collection(report: EvidenceReport) -> None:
    root, path, suite, nodes = report
    save(path, suite)
    with pytest.raises(ValueError, match="exact unfiltered"):
        validate_serial_release(path, root, nodes[:1])


def _required(parent: ET.Element[str], path: str) -> ET.Element[str]:
    child = parent.find(path)
    assert child is not None, path
    return child

"""Shared synthetic Git and JUnit evidence for release validation tests."""

from __future__ import annotations

import json
import shutil
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import TypeAlias

import pytest

from devtools.checks.host_platform import host_platform
from devtools.checks.test_run_evidence import (
    GIT_COMMIT_AFTER,
    GIT_COMMIT_BEFORE,
    GIT_DIRTY_AFTER,
    GIT_DIRTY_BEFORE,
    GIT_OBJECT_FORMAT_AFTER,
    GIT_OBJECT_FORMAT_BEFORE,
    GIT_TREE_AFTER,
    GIT_TREE_BEFORE,
    HOST_CAPABILITIES,
    MANIFEST,
    NODE_ID,
    PROVENANCE_MODE,
)
from devtools.git_source import git_source
from tests.support.git_repositories import commit_fixture

EvidenceReport: TypeAlias = tuple[Path, Path, "ET.Element[str]", tuple[str, str]]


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
        (HOST_CAPABILITIES, host_platform().manifest()),
        (MANIFEST, json.dumps(nodes)),
    ):
        ET.SubElement(properties, "property", name=name, value=value)
    for node in nodes:
        case = ET.SubElement(suite, "testcase", time="0.5")
        props = ET.SubElement(case, "properties")
        ET.SubElement(props, "property", name=NODE_ID, value=node)
    path = tmp_path / "run.xml"
    write_run_manifest(path, source.as_dict(), verified=True)
    return root, path, suite, nodes


def write_run_manifest(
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


def save(path: Path, suite: ET.Element[str]) -> None:
    ET.ElementTree(suite).write(path)

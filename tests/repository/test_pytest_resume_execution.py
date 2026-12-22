"""Bounded pytest turns retain honest process retirement records."""

import json
from collections.abc import Mapping, MutableMapping
from pathlib import Path
from typing import cast

import pytest

from devtools.checks import pytest_resume_execution as execution
from devtools.checks.guard_output import GuardResult
from devtools.checks.pytest_plan import PARALLEL_SHARD, Shard
from devtools.git_source import PreserveAcceptanceCheckoutError
from tests.support.git_repositories import commit_fixture


def _guard(outcome: str, cleanup: bool) -> GuardResult:
    return GuardResult(
        1,
        outcome,
        0 if outcome == "completed" else -1,
        1.0,
        1024,
        4096,
        "fixture",
        0.05,
        1,
        0,
        "fixture",
        cleanup,
    )


def _root(tmp_path: Path) -> Path:
    root = tmp_path / "repo"
    root.mkdir()
    (root / "source").write_text("fixture\n")
    commit_fixture(root)
    return root


@pytest.mark.parametrize("outcome", ("completed", "timeout"))
def test_shard_turn_persists_exact_guard(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, outcome: str
) -> None:
    root = _root(tmp_path)
    attempt = tmp_path / "attempt"
    expected = _guard(outcome, True)
    observed: dict[str, object] = {}

    def prelaunch(
        directory: Path, command: tuple[str, ...], environment: Mapping[str, str]
    ) -> None:
        assert (directory / "selection.json").is_file()
        observed["prelaunch_command"] = command
        observed["prelaunch_environment"] = dict(environment)

    def fake_guard(command: tuple[str, ...], **kwargs: object) -> GuardResult:
        observed.update(kwargs)
        observed["command"] = command
        (attempt / "all.log").write_text("guard log\n")
        return expected

    monkeypatch.setattr(execution, "run_guarded", fake_guard)
    shard = Shard("worker-0001", (("tests/test_a.py::test_a", False),), PARALLEL_SHARD)
    turn = execution.run_shard_turn(
        root,
        attempt,
        shard,
        environment={"PYTEST_ADDOPTS": "bad"},
        prelaunch=prelaunch,
    )
    record = json.loads((attempt / "guard.json").read_text())
    assert turn.guard == expected
    assert record["result"]["outcome"] == outcome
    assert record["child_started"] is True
    assert record["source_before"] == record["source_after"]
    assert record["command"] == list(cast(tuple[str, ...], observed["command"]))
    assert observed["prelaunch_command"] == observed["command"]
    assert observed["prelaunch_environment"] == observed["environment"]
    assert record["timeout_seconds"] == 120
    assert observed["environment"] == dict(turn.environment)
    assert "PYTEST_ADDOPTS" not in turn.environment
    assert json.loads((attempt / "selection.json").read_text()) == [
        ["tests/test_a.py::test_a", False]
    ]
    with pytest.raises(TypeError):
        cast(MutableMapping[str, str], turn.environment)["injected"] = "no"


def test_unconfirmed_retirement_persists_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = _root(tmp_path)
    attempt = tmp_path / "attempt"

    def unretired(*_args: object, **_kwargs: object) -> GuardResult:
        return _guard("timeout", False)

    monkeypatch.setattr(execution, "run_guarded", unretired)
    shard = Shard("worker-0001", (("tests/test_a.py::test_a", False),), PARALLEL_SHARD)
    with pytest.raises(PreserveAcceptanceCheckoutError, match="not confirmed"):
        execution.run_shard_turn(root, attempt, shard, environment={})
    assert (
        json.loads((attempt / "guard.json").read_text())["cleanup_confirmed"] is False
    )


def test_collection_uses_exact_full_release_selection(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks.pytest_commands import VALIDATION_MARK

    root = _root(tmp_path)
    attempt = tmp_path / "collection"
    observed: list[tuple[str, ...]] = []

    def fake_guard(command: tuple[str, ...], **_kwargs: object) -> GuardResult:
        observed.append(command)
        (attempt / "all.log").write_text("collection\n")
        return _guard("completed", True)

    monkeypatch.setattr(execution, "run_guarded", fake_guard)
    execution.run_collection_turn(root, attempt, environment={})
    command = observed[0]
    assert command.count("tests") == 1
    assert command[command.index("-m", 3) + 1] == VALIDATION_MARK
    assert "--collect-only" in command
    assert command[command.index("--release-collection") + 1] == str(
        attempt.resolve() / "nodes.json"
    )
    assert json.loads((attempt / "guard.json").read_text())["cleanup_confirmed"] is True


def test_versioned_framework_binds_sibling_site_packages(tmp_path: Path) -> None:
    version = tmp_path / "Cellar" / "python@3.15" / "3.15.3"
    framework = version / "Frameworks" / "Python.framework" / "Versions" / "3.15"
    framework.mkdir(parents=True)
    assert execution.python_installation_root(framework) == version.resolve()
    assert execution.python_installation_root(tmp_path) == tmp_path.resolve()

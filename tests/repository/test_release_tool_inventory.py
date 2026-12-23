"""A version observation can contend for the worker guard between shards."""

from pathlib import Path
from unittest.mock import Mock

import pytest

from devtools import runs
from devtools.checks.guard_output import GuardLockBusy


@pytest.mark.parametrize("busy", [1, 6])
def test_node_probe_distinguishes_contention_from_a_changed_tool(
    busy: int, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    probe = Mock()
    monkeypatch.setattr(runs, "pyright_version", Mock(return_value="installed"))
    monkeypatch.setattr(runs, "node_executable", lambda: Path("/node"))
    monkeypatch.setattr(runs, "run_guarded", probe)

    def observe(command: tuple[str, ...], *, output: Path, cwd: Path) -> Mock:
        assert command == ("/node", "--version") and cwd == tmp_path
        if probe.call_count <= busy:
            raise GuardLockBusy()
        output.write_text("v26.15.1\n")
        return Mock(outcome="completed")

    probe.side_effect = observe
    observed = {"node": runs.tool_versions(tmp_path)["node"]}
    expected = {"node": "v26.15.1"}
    if busy == 1:
        assert probe.call_count == 2
        runs.check_runner_versions(expected, observed)
        expected = {"node": "v25"}
    else:
        assert probe.call_count == 6
        assert observed["node"] == "unavailable"
    with pytest.raises(ValueError, match="runner tool versions changed: node"):
        runs.check_runner_versions(expected, observed)

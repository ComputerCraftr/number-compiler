"""Registered source-cycle release CLI admission and first-term controls."""

import json
from types import MappingProxyType

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.comma import source_cycle_store


@pytest.mark.parametrize("index", [1, 412987859, 412987861])
def test_missing_source_cycle_registry_fails_closed(
    index: int, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(
        source_cycle_store, "_CYCLE_RELEASES", MappingProxyType(dict[str, object]())
    )
    assert main(["a367620", "--nth", str(index), "--format", "json"]) == 3
    payload = json.loads(capsys.readouterr().out)
    assert payload["value"] is None
    assert payload["error"]["code"] == "unresolved_sequence_boundary"


def test_registered_source_cycle_returns_first_independent_value(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["a367620", "--nth", "1", "--format", "json"]) == 0
    assert json.loads(capsys.readouterr().out)["value"] == "20"

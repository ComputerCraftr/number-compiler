"""Public comma CLI routing and release admission."""

import json
from types import MappingProxyType

import pytest

from number_compiler.api.cli import main
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import CommaObservationOptions
from number_compiler.api.observation_types import ObservationId
from number_compiler.api.query_types import CommaTermQuery
from number_compiler.sequences.comma import source_cycle_store


@pytest.mark.parametrize(
    "extra",
    [
        ["--seed", "20"],
        ["--base", "10"],
        ["--radix", "2"],
        ["--start", "2"],
        ["--events", "1"],
        ["--max-comma-states", "0"],
        ["--max-comma-work", "0"],
        ["--info", "arithmetic.hensel"],
    ],
)
def test_comma_rejects_irrelevant_or_invalid_flags(extra: list[str]) -> None:
    if extra[0].startswith("--max-comma-"):
        assert main(["a367620", "--nth", "1", *extra]) == 2
    else:
        with pytest.raises(SystemExit) as error:
            main(["a367620", "--nth", "1", *extra])
        assert error.value.code == 2


def test_comma_preserves_oeis_index_and_deduplicates_information() -> None:
    request = parse_request(
        [
            "a367620",
            "--nth",
            "20000",
            "--info",
            "temporal.clock",
            "--info",
            "temporal.clock",
        ]
    )
    assert request is not None
    assert isinstance(request.execution, CommaTermQuery)
    assert request.index_unit == "oeis_index"
    assert request.observations == CommaObservationOptions(
        info=(ObservationId.TEMPORAL_CLOCK,)
    )
    assert request.execution.max_comma_states == 131072
    assert request.execution.max_comma_work == 1000000
    assert main(["a367620", "--nth", "0"]) == 2


@pytest.mark.parametrize("index", [1, 412987859, 412987861])
def test_missing_source_cycle_registry_fails_closed(
    index: int, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(source_cycle_store, "_CYCLE_RELEASES", MappingProxyType({}))
    assert main(["a367620", "--nth", str(index), "--format", "json"]) == 3
    payload = json.loads(capsys.readouterr().out)
    assert payload["value"] is None
    assert payload["error"]["code"] == "unresolved_sequence_boundary"


def test_registered_source_cycle_returns_first_independent_value(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["a367620", "--nth", "1", "--format", "json"]) == 0
    assert json.loads(capsys.readouterr().out)["value"] == "20"

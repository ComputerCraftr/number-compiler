"""Public comma CLI routing and release admission."""

import pytest

from number_compiler.api.cli import main
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import CommaObservationOptions, QueryRequest
from number_compiler.api.observation_types import ObservationId
from number_compiler.api.query_types import CommaTermQuery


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
    assert isinstance(request, QueryRequest)
    assert isinstance(request.execution, CommaTermQuery)
    assert request.index_unit == "oeis_index"
    assert request.observations == CommaObservationOptions(
        info=(ObservationId.TEMPORAL_CLOCK,)
    )
    assert request.execution.max_comma_states == 131072
    assert request.execution.max_comma_work == 1000000
    assert main(["a367620", "--nth", "0"]) == 2

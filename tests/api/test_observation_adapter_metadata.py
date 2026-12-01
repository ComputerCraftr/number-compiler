"""Common observer metadata must preserve family result status."""

from __future__ import annotations

from types import SimpleNamespace

import pytest

from number_compiler.api import registry_adapters
from number_compiler.api.cli_context import QueryContext
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.observation_adapters import publish_observation, publish_views
from number_compiler.api.observation_types import (
    OBSERVATION_REGISTRY,
    ObservationId,
)
from number_compiler.api.query_types import CollatzTermQuery, FermatTermQuery
from number_compiler.arithmetic.contracts.family_identity import FamilyId


def test_every_observation_has_a_category_and_matching_contract() -> None:
    assert set(OBSERVATION_REGISTRY) == set(ObservationId)
    assert all(key is spec.identifier for key, spec in OBSERVATION_REGISTRY.items())


@pytest.mark.parametrize("status", ("composite", "unknown", "unavailable"))
def test_common_metadata_preserves_observer_status(status: str) -> None:
    request = QueryRequest(FermatTermQuery(4))
    context = QueryContext(request, NumberCompiler())

    packet = publish_observation(
        context,
        ObservationId.NUMBER_THEORY_PRIMALITY,
        {"status": status, "decided": False},
    )

    assert packet["status"] == status
    assert packet["kind"] == ObservationId.NUMBER_THEORY_PRIMALITY.value
    assert packet["index"] == 4


def test_common_metadata_supplies_available_when_observer_has_no_status() -> None:
    request = QueryRequest(CollatzTermQuery(3, seed=27))
    context = QueryContext(request, NumberCompiler())

    packet = publish_observation(
        context, ObservationId.TEMPORAL_ACCUMULATOR, {"value": 7}
    )

    assert packet["status"] == "available"


def test_lazy_adapter_resolution_rejects_wrong_callable_shapes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    malformed = SimpleNamespace(
        prepare_noop=lambda: None,
        admit_noop=lambda: None,
        observe_noop=lambda: None,
    )

    def malformed_module(_name: str) -> SimpleNamespace:
        return malformed

    monkeypatch.setattr(registry_adapters, "import_module", malformed_module)

    with pytest.raises(TypeError, match="prepare adapter"):
        registry_adapters.resolve_observation_adapter(FamilyId.PRIME)


@pytest.mark.parametrize("invalid_status", [None, False, 0, "fabricated"])
def test_malformed_observation_status_is_not_promoted_to_available(
    invalid_status: object,
) -> None:
    request = QueryRequest(FermatTermQuery(4))
    context = QueryContext(request, NumberCompiler())
    with pytest.raises((TypeError, ValueError)):
        publish_observation(
            context,
            ObservationId.NUMBER_THEORY_PRIMALITY,
            {"status": invalid_status},
        )


def test_all_published_view_contracts_preserve_metadata_and_refusal() -> None:
    from number_compiler.api.family_registry import CAPABILITIES
    from number_compiler.api.query_types import (
        AntihydraTermQuery,
        CollatzEventQuery,
        DoubleReverseTermQuery,
        ExecutionQuery,
        FiveReverseTermQuery,
        ReverseAddTermQuery,
    )

    sources: dict[str, ExecutionQuery] = {
        "reverse-add": ReverseAddTermQuery(0, seed=1),
        "2rev10": DoubleReverseTermQuery(0, seed=1),
        "5rev10": FiveReverseTermQuery(0, seed=1),
        "collatz": CollatzTermQuery(0, seed=27),
        "antihydra": AntihydraTermQuery(0),
    }
    expected = {
        ("reverse-add", "arithmetic.modular", "dyadic"),
        ("reverse-add", "arithmetic.modular", "endpoint"),
        ("reverse-add", "arithmetic.modular", "residue"),
        ("reverse-add", "temporal.accumulator", "alternating"),
        ("reverse-add", "temporal.closed-form", "source-action"),
        ("2rev10", "arithmetic.modular", "dyadic"),
        ("2rev10", "arithmetic.modular", "residue"),
        ("2rev10", "arithmetic.modular", "mixed-adic"),
        ("2rev10", "temporal.clock", "residue-period"),
        ("2rev10", "temporal.clock", "defect-samples"),
        ("2rev10", "temporal.accumulator", "alternating"),
        ("2rev10", "temporal.closed-form", "endpoint"),
        ("2rev10", "temporal.closed-form", "source-action"),
        ("5rev10", "arithmetic.modular", "dyadic"),
        ("5rev10", "arithmetic.modular", "endpoint"),
        ("5rev10", "arithmetic.modular", "digit-field"),
        ("5rev10", "temporal.closed-form", "endpoint"),
        ("collatz", "arithmetic.modular", "endpoint"),
        ("collatz", "temporal.macro", "executed"),
        ("collatz", "temporal.accumulator", "single"),
        ("collatz", "temporal.accumulator", "alternating"),
        ("antihydra", "arithmetic.modular", "endpoint"),
        ("antihydra", "safety.ledger", "finite-guard"),
        ("antihydra", "safety.ledger", "finite-safety"),
        ("antihydra", "temporal.macro", "graph-action"),
    }
    observed = set()
    for family, spec in CAPABILITIES.items():
        for view in spec.views:
            key = (family.value, view.category.value, view.view.label)
            observed.add(key)
            source = (
                CollatzEventQuery(0, seed=27)
                if view.selector.value == "events"
                else sources[family.value]
            )
            context = QueryContext(QueryRequest(source), NumberCompiler())
            for status in ("available", "unknown", "unavailable"):
                packet = publish_views(
                    context,
                    view.category,
                    {view.view: {"status": status, "value": 7}},
                )
                assert packet["family"] == family.value
                assert packet["kind"] == view.category.value
                assert packet["status"] == status
                views = packet["views"]
                assert isinstance(views, dict)
                details = views[view.view.label]
                assert isinstance(details, dict)
                assert details["status"] == status
                assert details["law"] == view.law
                assert details["clock_unit"] == view.clock_unit
                assert details["coordinate"] == view.coordinate
                assert details["authority_scope"] == view.authority_scope
    assert observed == expected


@pytest.mark.parametrize("status", [None, False, "fabricated"])
def test_query_context_rejects_malformed_cached_observation_status(
    status: object,
) -> None:
    from number_compiler.api.cli_requests import parse_request

    request = parse_request(
        ["reverse-add", "--seed", "1", "--nth", "0", "--info", "temporal"]
    )
    assert isinstance(request, QueryRequest)
    context = QueryContext(request, NumberCompiler())
    packet = {
        "family": "reverse-add",
        "kind": "temporal",
        "index": 0,
        "index_unit": "iterations",
        "status": status,
    }
    from number_compiler.api.json_output import json_integers

    context.remember_information(ObservationId.TEMPORAL, json_integers(packet))
    with pytest.raises((TypeError, ValueError)):
        context.information()


def test_query_context_rejects_foreign_cached_observation_metadata() -> None:
    from number_compiler.api.cli_requests import parse_request

    request = parse_request(
        ["reverse-add", "--seed", "1", "--nth", "0", "--info", "temporal"]
    )
    assert isinstance(request, QueryRequest)
    context = QueryContext(request, NumberCompiler())
    context.remember_information(
        ObservationId.TEMPORAL,
        {
            "family": "collatz",
            "kind": "temporal",
            "index": 0,
            "index_unit": "iterations",
            "status": "snapshot",
        },
    )
    with pytest.raises(ValueError, match="metadata does not match"):
        context.information()

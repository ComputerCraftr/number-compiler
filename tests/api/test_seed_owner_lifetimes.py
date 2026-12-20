"""Seed owner and CLI parser caches have bounded retention."""

import gc
import weakref

from pytest import MonkeyPatch

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.api.cli_oeis import OEIS_COMMANDS
from number_compiler.api.cli_requests import stock_parser
from number_compiler.api.family_registry import CAPABILITIES
from number_compiler.api.reverse_payloads import DoubleReverseTermPayload
from number_compiler.arithmetic.contracts.family_identity import FamilyId


def test_seed_owners_evict_and_release_without_aliasing() -> None:
    compiler = NumberCompiler(max_cached_terms=2, shared_cache=False)
    first = compiler.project(DoubleReverseTermQuery(2, seed=1))
    assert isinstance(first.payload, DoubleReverseTermPayload)
    owner = first.payload.term
    reference = weakref.ref(owner)
    warm = compiler.project(DoubleReverseTermQuery(2, seed=1))
    assert isinstance(warm.payload, DoubleReverseTermPayload)
    assert warm.payload.term is owner
    for seed in range(2, 22):
        compiler.project(DoubleReverseTermQuery(2, seed=seed))
        assert compiler.powered_cache_info()["retained_terms"] <= 2
    assert compiler.powered_cache_info()["evictions"] == 19
    replacement = compiler.project(DoubleReverseTermQuery(2, seed=1))
    assert isinstance(replacement.payload, DoubleReverseTermPayload)
    assert replacement.payload.term is not owner
    assert replacement.materialize() == first.materialize()
    del first, warm, owner
    gc.collect()
    assert reference() is None
    retained = weakref.ref(replacement.payload.term)
    del replacement
    compiler.clear_powered_cache()
    gc.collect()
    assert retained() is None
    assert compiler.powered_cache_info()["retained_terms"] == 0


def test_stock_parser_reuses_bounded_schema_without_request_state() -> None:
    stock_parser.cache_clear()
    parser = stock_parser(FamilyId.DOUBLE_REVERSE, None)
    assert stock_parser(FamilyId.DOUBLE_REVERSE, None) is parser
    info = stock_parser.cache_info()
    assert info.hits == 1 and info.currsize == 1 and info.maxsize == 32
    reference = weakref.ref(parser)
    for family in CAPABILITIES:
        stock_parser(family, None)
    for route in OEIS_COMMANDS:
        stock_parser(None, route)
    assert stock_parser.cache_info().currsize == len(CAPABILITIES) + len(OEIS_COMMANDS)
    assert stock_parser(FamilyId.DOUBLE_REVERSE, None) is parser
    del parser
    stock_parser.cache_clear()
    gc.collect()
    assert reference() is None
    assert stock_parser.cache_info().currsize == 0


def test_comma_owner_reuse_requires_exact_shared_cache_and_live_owner() -> None:
    from number_compiler.api.comma_term import CommaTermPayload
    from number_compiler.api.query_types import CommaTermQuery
    from number_compiler.resources.process_cache import (
        ProcessCache,
        temporary_process_cache,
    )

    compiler = NumberCompiler(max_cached_terms=1)
    query = CommaTermQuery(1)
    with temporary_process_cache(ProcessCache()) as first_cache:
        first = compiler.project(query).payload
        assert isinstance(first, CommaTermPayload)
        warm = compiler.project(query).payload
        assert isinstance(warm, CommaTermPayload)
        assert warm.term is first.term
        with temporary_process_cache(ProcessCache()) as second_cache:
            assert first_cache is not None and second_cache is not None
            assert first_cache.generation == second_cache.generation
            second = compiler.project(query).payload
            assert isinstance(second, CommaTermPayload)
            assert second.term is not first.term
            second.term.close()
            replacement = compiler.project(query).payload
            assert isinstance(replacement, CommaTermPayload)
            assert replacement.term is not second.term
            assert compiler.powered_cache_info()["retained_terms"] == 1


def test_double_reverse_large_live_dag_drops_cache_not_caller(
    monkeypatch: MonkeyPatch,
) -> None:
    from number_compiler.api import number_api

    monkeypatch.setattr(
        number_api, "_DOUBLE_REVERSE_RETENTION", (100, 100), raising=False
    )
    compiler = NumberCompiler()
    warm_query = DoubleReverseTermQuery(0, seed=7)
    warm = compiler.project(warm_query).payload
    assert isinstance(warm, DoubleReverseTermPayload)
    query = DoubleReverseTermQuery(32, seed=196)
    term = compiler.project(query)
    assert isinstance(term.payload, DoubleReverseTermPayload)
    owner = term.payload.term
    ref = weakref.ref(owner)
    assert owner.resource_ledger.nodes < 100
    assert compiler.powered_cache_info()["retained_terms"] == 2
    expected = NumberCompiler(max_cached_terms=0).project(query).materialize()
    assert term.materialize() == expected
    assert owner.resource_ledger.nodes > 100
    assert owner.resource_ledger.max_nodes is None
    assert compiler.powered_cache_info()["retained_terms"] == 1
    assert term.materialize() == expected
    assert compiler.project(warm_query).payload == warm
    del owner, term
    gc.collect()
    assert ref() is None


def test_double_reverse_retention_counts_uncompressed_source(
    monkeypatch: MonkeyPatch,
) -> None:
    from number_compiler.api import number_api

    compiler = NumberCompiler()
    # This seed has a very small grammar but the owner still holds the
    # uncompressed source tuple and all of the request's qualification data.
    seed = int("1" * 128)
    query = DoubleReverseTermQuery(0, seed=seed)
    cold = NumberCompiler(max_cached_terms=0).project(query).payload
    assert isinstance(cold, DoubleReverseTermPayload)
    nodes = cold.term.resource_ledger.nodes
    entries = cold.term.resource_ledger.entries
    fixed = 128 + (seed.bit_length() + 63) // 64 + 3
    monkeypatch.setattr(
        number_api, "_DOUBLE_REVERSE_RETENTION", (nodes + fixed - 1, entries)
    )
    first = compiler.project(query)
    assert first.materialize() == seed
    assert compiler.powered_cache_info()["retained_terms"] == 0

    monkeypatch.setattr(
        number_api, "_DOUBLE_REVERSE_RETENTION", (nodes + fixed, entries)
    )
    admitted = compiler.project(query).payload
    assert compiler.project(query).payload == admitted
    assert compiler.powered_cache_info()["retained_terms"] == 1


def test_wide_double_reverse_preserves_warm_owner_under_default_limits() -> None:
    from random import Random

    rng = Random(512)
    seed = int("2" + "".join(str(rng.randrange(10)) for _ in range(399)))
    compiler = NumberCompiler()
    query = DoubleReverseTermQuery(256, seed=seed)
    first = compiler.project(query)
    assert isinstance(first.payload, DoubleReverseTermPayload)
    value = first.materialize()
    second = compiler.project(query)
    assert isinstance(second.payload, DoubleReverseTermPayload)
    assert second.payload.term is first.payload.term
    assert second.materialize() == value


def test_double_reverse_default_retention_does_not_refuse_large_request() -> None:
    from random import Random

    rng = Random(512)
    seed = int("2" + "".join(str(rng.randrange(10)) for _ in range(799)))
    compiler = NumberCompiler()
    query = DoubleReverseTermQuery(256, seed=seed)
    first = compiler.project(query)
    assert isinstance(first.payload, DoubleReverseTermPayload)
    value = first.materialize()
    ledger = first.payload.term.resource_ledger
    assert ledger.max_nodes is None and ledger.max_cache_entries is None
    assert compiler.powered_cache_info()["retained_terms"] == 0
    assert first.materialize() == value
    second = compiler.project(query)
    assert isinstance(second.payload, DoubleReverseTermPayload)
    assert second.payload.term is not first.payload.term
    assert second.materialize() == value


def test_retired_owner_cannot_revoke_replacement_or_reach_compiler_cache(
    monkeypatch: MonkeyPatch,
) -> None:
    from number_compiler.api import number_api
    from number_compiler.resources.ownership import audit_execution_ownership

    monkeypatch.setattr(number_api, "_DOUBLE_REVERSE_RETENTION", (100, 100))
    compiler = NumberCompiler(max_cached_terms=1)
    query = DoubleReverseTermQuery(32, seed=196)
    original = compiler.project(query)
    compiler.clear_powered_cache()
    replacement = compiler.project(query)
    assert isinstance(original.payload, DoubleReverseTermPayload)
    assert isinstance(replacement.payload, DoubleReverseTermPayload)
    assert replacement.payload.term is not original.payload.term
    ledger = replacement.payload.term.resource_ledger
    assert not audit_execution_ownership(ledger).violations
    original.materialize()
    assert original.payload.term.resource_ledger.nodes > 100
    assert compiler.project(query).payload == replacement.payload
    assert compiler.powered_cache_info()["evictions"] == 0
    reference = weakref.ref(compiler)
    del compiler
    gc.collect()
    assert reference() is None
    assert replacement.materialize() == original.materialize()

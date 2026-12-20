"""Seed owner and CLI parser caches have bounded retention."""

import gc
import weakref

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

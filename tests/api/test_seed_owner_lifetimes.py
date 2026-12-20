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

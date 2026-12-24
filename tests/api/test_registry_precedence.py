"""Registry controls for already-issued reversal sources; no new authority."""

from typing import NoReturn

import pytest

from number_compiler import NumberCompiler, ReverseAddTermQuery, Xor2Rev8TermQuery
from number_compiler.api.reverse_payloads import PoweredReverseAddTermPayload
from number_compiler.sequences.reverse_add.admission.source_images import (
    ReverseSourceImageAdapter,
)
from number_compiler.sequences.xor_rev8 import padded_pair
from number_compiler.sequences.xor_rev8.term import XorRev8Term


def _xor_literal(seed: int, ticks: int) -> int:
    for _ in range(ticks):
        seed ^= 2 * int(format(seed, "o")[::-1], 8)
    return seed


@pytest.mark.parametrize("seed,ticks", ((1, 64), (1, 65), (3, 64), (3, 65)))
def test_cartier_precedes_opt_in_padded_route_at_registry(
    seed: int, ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    expected = _xor_literal(seed, ticks)

    def forbidden(*_args: object, **_kwargs: object) -> NoReturn:
        raise AssertionError("Cartier source fell through to another constructor")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    monkeypatch.setattr(padded_pair, "issue_padded_pair", forbidden)
    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    compiler = NumberCompiler(shared_cache=False)
    try:
        projected = compiler.project(
            Xor2Rev8TermQuery(ticks, seed=seed, max_fallback_steps=0)
        )
        assert projected.materialize(max_bits=512) == expected
        metrics = projected.execution_metrics()
        assert metrics is not None
        work = dict(metrics.construction.xor_rev8_work or ())
        assert (work.get("cartier_compiled_sections", 0) > 0) == (
            ticks + (seed == 3) > 64
        )
        assert work.get("padded_entry_admissions", 0) == 0
        assert work.get("literal_steps", 0) == 0
    finally:
        compiler.clear_powered_cache()


def test_q19_registry_retains_source_bound_composite(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed, ticks = 196, 8
    expected = seed
    for _ in range(ticks):
        expected += int(str(expected)[::-1])

    def forbidden(*_args: object, **_kwargs: object) -> NoReturn:
        raise AssertionError("Q19 composite descended to a source primitive")

    monkeypatch.setattr(ReverseSourceImageAdapter, "apply_primitive", forbidden)
    compiler = NumberCompiler(shared_cache=False)
    try:
        projected = compiler.project(ReverseAddTermQuery(ticks, seed=seed))
        assert isinstance(projected.payload, PoweredReverseAddTermPayload)
        assert projected.materialize(max_bits=4096) == expected
        work = projected.payload.term.resource_ledger.counters
        assert work.get("reverse_q19_root_bootstrap_publications", 0) > 0
        assert work.get("reverse_source_punctured_completed_child_publications", 0) > 0
        assert work.get("reverse_q19_punctured_t2_applications", 0) > 0
        assert work.get("reverse_q19_punctured_t4_applications", 0) > 0
    finally:
        compiler.clear_powered_cache()

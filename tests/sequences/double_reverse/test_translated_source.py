"""Literal controls for source-issued translating decimal strips."""

from __future__ import annotations

import json
from random import Random

import pytest

from devtools.verification.oracles.sequence_arithmetic import reverse_multiply_literal
from number_compiler.api.cli import main
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.reflected_translation import (
    analyze_translating_strip,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.source_adapter import (
    DoubleReverseSourceAdapter,
)
from number_compiler.sequences.double_reverse.source_types import DoubleReverseSource
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    growth_ports,
)
from tests.support.private_attributes import private_test_attribute


def _issued_source(term: DoubleReverseTerm) -> DoubleReverseSource:
    source = private_test_attribute(term, "_source")
    assert isinstance(source, DoubleReverseSource)
    return source


def _source(first: str, last: str, choices: list[int]) -> str:
    tiles = ("029703297", "029702967")
    return first + "".join(tiles[choice] for choice in choices) + last


@pytest.mark.parametrize(
    "edges", (("17", "42"), ("17", "68"), ("48", "42"), ("49", "88"))
)
@pytest.mark.parametrize("ticks", (16, 32, 64, 128))
def test_source_strip_projects_physical_digits_without_temporal_rows(
    edges: tuple[str, str], ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    rng = Random(ticks + int(edges[0] + edges[1]))
    choices = [rng.randrange(2) for _ in range(50)]
    assert len(set(choices)) == 2
    source = _source(*edges, choices)
    expected = str(reverse_multiply_literal(int(source), ticks, 2))
    term = DoubleReverseTerm(int(source), ticks)
    try:
        assert _issued_source(term).translating_phase is not None
        phase = _issued_source(term).translating_phase
        half = ticks // 2
        left, right = growth_ports(phase, half)
        assert len(expected) == len(source) + left + right

        def forbidden(*_args: object, **_kwargs: object) -> int:
            pytest.fail("translated projection constructed a temporal row")

        monkeypatch.setattr(DoubleReverseSourceAdapter, "_apply_word", forbidden)
        monkeypatch.setattr(DoubleReverseTemporalHashlife, "pointed_stencil", forbidden)
        chart = len(source) // 2
        position = len(source) + right - 1 - chart
        for p in range(position, position + 8):
            assert term.digit(p) == int(expected[-1 - p])
        stencil = term.pointed_stencil(position)
        assert stencil.digit == int(expected[-1 - position])
        assert stencil.width == len(expected)
        assert stencil.prefix_steps == 0
        assert term.resource_ledger.counters["reflected_strip_digit_hits"] == 9
        assert term.resource_ledger.counters["reflected_strip_guard_admissions"] == 1
        for name in (
            "double_reverse_hashlife_tile_selections",
            "double_reverse_pointed_stencil_tiles",
            "double_reverse_packed_diagonal_row_evaluations",
            "double_reverse_pointed_border_entry_steps",
            "double_reverse_native_dense_endpoints",
            "double_reverse_native_dense_word_updates",
        ):
            assert term.resource_ledger.counters[name] == 0
        assert term.published_image is None
    finally:
        term.dispose()


def test_strip_checks_slp_repeat_and_joins() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "test-translation", "double_reverse")
    scratch = ledger.register("test-translation-scratch", "temporary_work")
    try:
        good = arena.word(tuple(map(int, "029703297")))
        joined = arena.repeat(good, 32)
        assert analyze_translating_strip(
            arena, joined, 2, 0, arena.nodes[joined].length, ledger, scratch
        ).translates
        bad = arena.concat(good, arena.word((9, 9, 9)))
        assert not analyze_translating_strip(
            arena, bad, 2, 0, arena.nodes[bad].length, ledger, scratch
        ).translates
    finally:
        arena.dispose()
        ledger.mark_disposed(scratch)
    assert ledger.nodes == ledger.entries == 0


def test_guard_refuses_mutated_seam_and_preserves_exact_fallback() -> None:
    source = _source("17", "42", [0, 1] * 22)
    altered = source[:75] + "5555" + source[79:]
    term = DoubleReverseTerm(int(altered), 32)
    try:
        assert _issued_source(term).translating_phase is None
        expected = str(reverse_multiply_literal(int(altered), 32, 2))
        assert term.digit(60) == int(expected[-61])
        assert "reflected_strip_digit_hits" not in term.resource_ledger.counters
        assert term.resource_ledger.counters["reflected_strip_guard_refusals"] == 1
    finally:
        term.dispose()


def test_mutated_issued_source_is_rejected() -> None:
    source = _source("17", "42", [0, 1] * 22)
    term = DoubleReverseTerm(int(source), 32)
    try:
        assert _issued_source(term).translating_phase is not None
        object.__setattr__(_issued_source(term), "translating_phase", 3)
        with pytest.raises(ValueError, match="source binding"):
            term.digit(100)
    finally:
        term.dispose()


def test_cli_stencil_reports_real_source_admission(
    capsys: pytest.CaptureFixture[str],
) -> None:
    source = _source("17", "42", [index.bit_count() % 2 for index in range(40)])
    expected = str(reverse_multiply_literal(int(source), 64, 2))
    phase = 1
    _left, right = growth_ports(phase, 32)
    position = len(source) + right - 1 - len(source) // 2
    assert (
        main(
            [
                "2rev10",
                "--seed",
                source,
                "--nth",
                "64",
                "--no-value",
                "--info",
                "spatial.stencil",
                "--spatial-stencil-position",
                str(position),
                "--info",
                "metrics",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["info"]["spatial.stencil"]["digit"] == int(expected[-1 - position])
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"][
            "reflected_strip_work"
        ]
    )
    assert work["guard_admissions"] == 1 and work["digit_hits"] == 1
    assert work["guard_nodes"] > 0


def test_tight_strip_budget_uses_the_existing_exact_fallback() -> None:
    source = _source("17", "42", [index.bit_count() % 2 for index in range(30)])
    term = DoubleReverseTerm(
        int(source), 32, max_context_nodes=600, max_cache_entries=600
    )
    try:
        assert _issued_source(term).translating_phase is None
        assert (
            term.resource_ledger.counters["reflected_strip_guard_budget_refusals"] == 1
        )
        position = len(source) + 8 - 1 - len(source) // 2
        assert term.digit(position) == int(
            str(reverse_multiply_literal(int(source), 32, 2))[-1 - position]
        )
        assert "reflected_strip_digit_hits" not in term.resource_ledger.counters
    finally:
        term.dispose()


def test_outside_certified_cone_uses_the_existing_exact_fallback() -> None:
    source = _source("17", "42", [index.bit_count() % 2 for index in range(30)])
    term = DoubleReverseTerm(int(source), 32)
    try:
        assert _issued_source(term).translating_phase is not None
        expected = str(reverse_multiply_literal(int(source), 32, 2))
        assert term.digit(0) == int(expected[-1])
        assert "reflected_strip_digit_hits" not in term.resource_ledger.counters
    finally:
        term.dispose()

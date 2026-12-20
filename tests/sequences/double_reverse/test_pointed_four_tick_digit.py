"""A source-authenticated four-tick digit may discard outgoing seam ports."""

from __future__ import annotations

from itertools import product

import pytest

from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import DoubleReverseTermQuery
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.sequences.double_reverse.pointed_four_tick_digit import (
    four_tick_source_digit,
    four_tick_source_responses,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
    growth_ports,
)
from tests.sequences.reverse_add.support.reverse_add_source_data import (
    iterate_double_reverse,
)


@pytest.mark.validation
def test_four_gate_digit_matches_all_literal_local_windows() -> None:
    for a, b, c, d, e in product(range(10), repeat=5):
        first = stencil_cell(e, d, c)
        second = stencil_cell(d, c, b)
        third = stencil_cell(c, b, a)
        assert four_tick_source_digit((a, b, c, d, e)) == stencil_cell(
            first, second, third
        )


@pytest.mark.parametrize("seed", (173488, 1768742, 4957342, 174388, 1763388))
def test_pointed_receiver_consumes_digit_action_before_cone(
    seed: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    expected = iterate_double_reverse(seed, 4)

    def forbidden(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("four-tick point opened a temporal cone")

    with DoubleReverseTerm(seed, 4, max_steps=128) as term:
        engine = term.temporal_engine
        phase = engine.certify(term.source_root)
        assert phase is not None
        left, _right = growth_ports(phase, 2)
        source_width = term.source_arena.nodes[term.source_root].length
        for index, digit in enumerate(str(expected)):
            center = index - left
            with monkeypatch.context() as patch:
                if 2 <= center and center + 2 < source_width:
                    patch.setattr(
                        DoubleReverseTemporalHashlife,
                        "cone_step_for_pointed_window",
                        forbidden,
                    )
                point = engine.pointed_stencil(term.source_root, 2, phase, index)
            assert point.digit == int(digit)
            assert point.width == len(str(expected))
        with pytest.raises(ValueError):
            engine.pointed_stencil(term.source_root, 2, (phase + 1) % 4, 0)
        with pytest.raises(IndexError):
            engine.pointed_stencil(term.source_root, 2, phase, len(str(expected)))
        assert term.published_image is None


def test_digit_action_rejects_non_decimal_and_short_sources() -> None:
    with pytest.raises(ValueError):
        four_tick_source_digit((0, 0, 0, 0, 10))
    with pytest.raises(ValueError):
        four_tick_source_digit((False, 0, 0, 0, 0))


@pytest.mark.parametrize(("word", "reads"), (("5085", 4), ("0852", 5)))
def test_receiving_relation_contracts_only_equal_inlets(
    word: str, reads: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.sequences.double_reverse import temporal_hashlife_pointed

    # LSD-first 5-cell window has one unknown selector followed by this word.
    seed = int("17" + word[::-1] + "88")
    source_digits = str(seed)
    center = 3
    selected: list[int] = []
    original = symbol_at

    def counted(arena: LedgerSLPArena, root: int, index: int) -> int:
        selected.append(index)
        return original(arena, root, index)

    with DoubleReverseTerm(seed, 4, max_steps=128) as term:
        engine = term.temporal_engine
        phase = engine.certify(term.source_root)
        assert phase is not None
        left, _ = growth_ports(phase, 2)
        with monkeypatch.context() as patch:
            patch.setattr(temporal_hashlife_pointed, "symbol_at", counted)
            point = engine.pointed_stencil(term.source_root, 2, phase, center + left)
        assert len(selected) == reads
        assert point.digit == int(str(iterate_double_reverse(seed, 4))[center + left])
        assert term.published_image is None
    assert source_digits[center - 1 : center + 3] == word[::-1]
    low, high = four_tick_source_responses(
        (int(word[0]), int(word[1]), int(word[2]), int(word[3]))
    )
    assert (low == high) == (reads == 4)


def test_bounded_ledger_keeps_existing_causal_path(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import pointed_four_tick_digit

    def forbidden(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("bounded ledger entered the optional digit action")

    monkeypatch.setattr(
        pointed_four_tick_digit, "four_tick_source_responses", forbidden
    )
    with DoubleReverseTerm(173488, 4, max_context_nodes=100_000) as term:
        engine = term.temporal_engine
        phase = engine.certify(term.source_root)
        assert phase is not None
        left, _right = growth_ports(phase, 2)
        index = left + 2
        point = engine.pointed_stencil(term.source_root, 2, phase, index)
        value = iterate_double_reverse(173488, 4)
        assert point.digit == int(str(value)[index])


def test_public_digit_demand_skips_temporal_cone(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("public digit request opened a temporal cone")

    monkeypatch.setattr(
        DoubleReverseTemporalHashlife, "cone_step_for_pointed_window", forbidden
    )
    value = iterate_double_reverse(173488, 4)
    with DoubleReverseTerm(173488, 4, max_steps=128) as source:
        phase = source.temporal_engine.certify(source.source_root)
        assert phase is not None
        left, _right = growth_ports(phase, 2)
        position = len(str(value)) - 1 - (left + 2)
    compiler = NumberCompiler()
    query = DoubleReverseTermQuery(4, seed=173488, max_steps=128)
    assert compiler.project_digit(query, position) == int(str(value)[-position - 1])


def test_production_reads_share_clipped_walks() -> None:
    from unittest.mock import patch

    from number_compiler.arithmetic.automata.slp_walks import iter_symbols
    from number_compiler.sequences.double_reverse import (
        temporal_hashlife_pointed,
        temporal_hashlife_slp,
    )

    with DoubleReverseTerm(173488, 0, max_steps=8) as term:
        engine = term.temporal_engine
        phase = engine.certify(term.source_root)
        assert phase is not None
        with patch.object(
            temporal_hashlife_pointed, "iter_symbols", wraps=iter_symbols
        ) as walk:
            assert engine.pointed_window(term.source_root, 0, phase, 1, 4) == (
                7,
                3,
                4,
                8,
            )
            assert walk.call_count == 1
            assert (walk.call_args.kwargs["begin"], walk.call_args.kwargs["end"]) == (
                1,
                5,
            )

    with DoubleReverseTerm(11, 0, max_steps=1) as term:
        with patch.object(
            temporal_hashlife_slp, "iter_symbols", wraps=iter_symbols
        ) as walk:
            assert term.first_palindrome_within(1) == 1
            assert walk.call_count == 2
            assert walk.call_args_list[1].kwargs["reverse"] is True


def test_public_fallback_band_walks_completed_endpoint_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from unittest.mock import patch

    from number_compiler.arithmetic.automata.slp_walks import iter_symbols
    from number_compiler.sequences.double_reverse import translated_source

    # The initial row is exact without a translated strip or time advance.
    seed_text = "1734881234567890" * 16
    expected = tuple(map(int, reversed(seed_text)))

    def no_translation(*_args: object) -> None:
        return None

    monkeypatch.setattr(translated_source, "translated_band", no_translation)
    with DoubleReverseTerm(int(seed_text), 0, max_steps=1) as term:
        assert term.issued_completed_endpoint_root() is None
        with patch.object(
            translated_source, "iter_symbols", wraps=iter_symbols
        ) as walk:
            assert term.read_digit_band(0, len(expected)) == expected
            assert walk.call_count == 1
            assert walk.call_args.kwargs["end"] == len(expected) - 1
            assert walk.call_args.kwargs["reverse"] is True
            assert term.read_digit_band(3, 18) == expected[3:21]
            assert walk.call_count == 2
            assert walk.call_args.kwargs["end"] == len(expected) - 3
            with pytest.raises(IndexError, match=str(len(expected))):
                term.read_digit_band(len(expected) - 1, 2)
            assert walk.call_count == 2


def test_cold_public_short_band_shares_one_certified_cone() -> None:
    from unittest.mock import patch

    from number_compiler.api.reverse_payloads import DoubleReverseTermPayload
    from number_compiler.sequences.double_reverse import temporal_hashlife_pointed
    from number_compiler.sequences.double_reverse.source_adapter import (
        DoubleReverseSourceAdapter,
    )

    query = DoubleReverseTermQuery(32, seed=1)
    literal = tuple(map(int, reversed(str(iterate_double_reverse(1, 32)))))
    projected = NumberCompiler().project(query)
    assert isinstance(projected.payload, DoubleReverseTermPayload)
    with (
        patch.object(
            DoubleReverseSourceAdapter,
            "certified_prefix_entry",
            autospec=True,
            side_effect=DoubleReverseSourceAdapter.certified_prefix_entry,
        ) as prefix,
        patch.object(
            temporal_hashlife_pointed,
            "_pointed_causal_window",
            wraps=temporal_hashlife_pointed._pointed_causal_window,
        ) as window,
    ):
        assert projected.read_digit_band(0, 3) == literal[:3]
        assert prefix.call_count == window.call_count == 1
        assert window.call_args.args[-1] == 3
        assert projected.payload.term.issued_completed_endpoint_root() is None
        with pytest.raises(IndexError, match=str(len(literal))):
            projected.read_digit_band(len(literal) - 1, 2)
        assert prefix.call_count == 2
        assert window.call_count == 1


def test_public_short_band_prefix_refusal_keeps_exact_endpoint_fallback() -> None:
    from number_compiler.api.reverse_payloads import DoubleReverseTermPayload

    # The short seed has not entered a supported border class early enough
    # for a two-tick pointed step at generation 6.
    projected = NumberCompiler().project(DoubleReverseTermQuery(6, seed=1))
    assert isinstance(projected.payload, DoubleReverseTermPayload)
    assert projected.payload.term.issued_completed_endpoint_root() is None
    assert projected.read_digit_band(0, 2) == (2, 4)
    assert projected.payload.term.issued_completed_endpoint_root() is not None

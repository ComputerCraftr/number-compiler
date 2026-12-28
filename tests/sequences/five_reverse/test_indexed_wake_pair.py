"""The moving wake interval comes from the actual physical two-tick source."""

from __future__ import annotations

from collections.abc import Callable
from typing import cast

import pytest

from number_compiler.resources.metric_keys import arithmetic_automata as keys
from number_compiler.resources.metric_keys.five_reverse import (
    FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS,
)
from number_compiler.sequences.five_reverse.indexed_wake import issue_indexed_wake_pair
from number_compiler.sequences.five_reverse.padded_edge import (
    FIVE_PADDED_EDGE,
    FIVE_PADDED_EDGE_PHASES,
    FIVE_PADDED_LOW_SUFFIX,
    five_high_face_trim,
    five_padded_cell,
)
from number_compiler.sequences.five_reverse.source_adapter import (
    FiveReverseSource,
    FiveReverseSourceAdapter,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.private_attributes import private_test_attribute


def _unexpected_evaluation(*_args: object) -> None:
    pytest.fail("unexpected endpoint evaluation or physical replay")


def _seed(extra: str) -> int:
    low = "512966670" + "3" * 25 + "2970" * 24 + extra + "1" * 25
    low += ("7" + "33516483" * 50)[::-1]
    return int(low[::-1])


def _physical(value: int) -> int:
    return 5 * int(str(value)[::-1])


def _source(
    term: FiveReverseTerm,
) -> tuple[FiveReverseSourceAdapter, FiveReverseSource, int]:
    return (
        cast(FiveReverseSourceAdapter, private_test_attribute(term, "_adapter")),
        cast(FiveReverseSource, private_test_attribute(term, "_source")),
        cast(int, private_test_attribute(term, "_scratch_owner")),
    )


def test_real_moving_band_uses_actual_source_without_endpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    outputs: list[tuple[int, ...]] = []
    for changed in ("0", "2"):
        seed = _seed(changed)
        expected = _physical(_physical(seed))
        expected_digits = tuple(int(x) for x in str(expected)[::-1][130:136])
        with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=8192) as term:
            adapter, source, scratch = _source(term)
            pair = issue_indexed_wake_pair(adapter, source, 130, 6, scratch)
            assert pair is not None
            assert pair.source is source and pair.start == 130
            assert pair.source_clock == 0 and pair.target_clock == 2
            assert pair.high_face == tuple(int(x) for x in str(seed)[:4])
            assert pair.source_width == len(str(seed))
            assert pair.first_width == len(str(_physical(seed)))
            assert pair.terminal_width == len(str(expected))
            assert pair.low_trim == 0 and pair.clearance == 25
            high = str(seed)
            assert pair.high_trim == five_high_face_trim(int(high[0]), int(high[1]))
            actual = tuple(stage.digit for stage in pair.stages)
            assert actual == expected_digits
            source_digits = tuple(int(x) for x in str(seed)[::-1])
            assert pair.inlet == source_digits[128:130]
            assert pair.outlet == source_digits[134:136]
            assert actual == tuple(
                five_padded_cell(*source_digits[i - 2 : i + 1]) for i in range(130, 136)
            )
            assert (
                term.resource_ledger.counters[
                    keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
                ]
                == len(FIVE_PADDED_EDGE) + 26 + 4 + 4 + 6 + 2
            )
            assert term.resource_ledger.peak_nodes > 0
            monkeypatch.setattr(
                FiveReverseTerm,
                "_next",
                _unexpected_evaluation,
            )
            assert term.read_digit_band(130, 6) == expected_digits
            assert not term.has_cached_endpoint()
            outputs.append(actual)
    assert outputs[0] != outputs[1]


def test_refuses_wrong_phase_edge_width_and_source_binding() -> None:
    seed = _seed("0")
    with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert issue_indexed_wake_pair(adapter, source, 1, 1, scratch) is None
        assert (
            issue_indexed_wake_pair(adapter, source, len(str(seed)) - 1, 1, scratch)
            is None
        )
        with pytest.raises(ValueError, match="foreign"):
            issue_indexed_wake_pair(
                adapter, FiveReverseSource(source.issuer, seed), 130, 1, scratch
            )
    with FiveReverseTerm(seed + 1, 2, max_steps=2, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert (seed + 1) % 10 ** len(FIVE_PADDED_EDGE) != FIVE_PADDED_LOW_SUFFIX
        assert issue_indexed_wake_pair(adapter, source, 130, 1, scratch) is None
    with FiveReverseTerm(seed, 4, max_steps=4, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert issue_indexed_wake_pair(adapter, source, 130, 1, scratch) is None
    with FiveReverseTerm(
        seed, 2, max_steps=2, max_state_bits=8192, max_context_nodes=1
    ) as term:
        adapter, source, scratch = _source(term)
        assert issue_indexed_wake_pair(adapter, source, 130, 1, scratch) is None
        assert (
            term.resource_ledger.counters.get(
                keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, 0
            )
            == 0
        )


def test_refused_edge_falls_back_to_actual_physical_route(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = _seed("0") + 1
    expected = _physical(_physical(seed))
    expected_digits = tuple(int(x) for x in str(expected)[::-1][130:136])
    original = cast(
        Callable[[FiveReverseTerm, int], int],
        private_test_attribute(FiveReverseTerm, "_next"),
    )
    calls: list[int] = []

    def next_value(self: FiveReverseTerm, value: int) -> int:
        calls.append(1)
        return original(self, value)

    monkeypatch.setattr(FiveReverseTerm, "_next", next_value)
    with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=8192) as term:
        assert term.read_digit_band(130, 6) == expected_digits
        assert len(calls) == 2
        assert term.has_cached_endpoint()
        assert term.resource_ledger.counters[
            keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
        ] >= len(FIVE_PADDED_EDGE)


def test_indexed_pair_matches_varied_high_faces_and_positions() -> None:
    import random

    randomizer = random.Random(1701)
    for _ in range(40):
        high = str(randomizer.randrange(10, 100))
        middle = "".join(str(randomizer.randrange(10)) for _ in range(30))
        seed = int(
            high
            + middle
            + "0792"
            + "33333"
            + str(FIVE_PADDED_LOW_SUFFIX).zfill(len(FIVE_PADDED_EDGE))
        )
        expected = _physical(_physical(seed))
        for start in (20, 27, 35):
            with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=1024) as term:
                result = term.read_digit_band(start, 4)
                assert result == tuple(
                    int(x) for x in str(expected)[::-1][start : start + 4]
                )
                assert not term.has_cached_endpoint()


def test_changed_high_width_and_clock_are_rejected(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import replace

    from number_compiler.sequences.five_reverse import indexed_wake
    from number_compiler.sequences.five_reverse.prefix_guard import (
        PrefixGuardResult,
        guard_from_source_parts,
    )

    seed = _seed("0")

    def changed_guard(a: int, b: int, c: int, d: int, e: int) -> PrefixGuardResult:
        actual = guard_from_source_parts(a, b, c, d, e)
        assert actual is not None and actual.second_widths is not None
        widths = tuple(value + 1 for value in actual.second_widths)
        return replace(
            actual, second_widths=cast(tuple[int, int, int, int, int], widths)
        )

    with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        monkeypatch.setattr(indexed_wake, "guard_from_source_parts", changed_guard)
        with pytest.raises(ArithmeticError, match="high width"):
            issue_indexed_wake_pair(adapter, source, 130, 1, scratch)
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS]
            == len(FIVE_PADDED_EDGE) + 26 + 4 + 4
        )
        term.generation = 4
        with pytest.raises(ValueError, match="binding changed"):
            issue_indexed_wake_pair(adapter, source, 130, 1, scratch)
        term.generation = 2


def test_changed_supplier_is_refused_after_charged_acquisition() -> None:
    seed = _seed("0") + 2 * 10**34
    with FiveReverseTerm(seed, 2, max_steps=2, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert issue_indexed_wake_pair(adapter, source, 130, 6, scratch) is None
        assert (
            term.resource_ledger.counters[keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS]
            == len(FIVE_PADDED_EDGE) + 26 + 4
        )
        assert term.resource_ledger.peak_nodes > 0
        assert not term.has_cached_endpoint()


def test_reblocked_pair_reads_actual_prior_seam_without_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse.indexed_wake import (
        issue_reblocked_wake_pair,
    )

    outputs: list[tuple[int, ...]] = []
    for changed in ("0", "2"):
        seed = _seed(changed)
        first, prior = _physical(seed), _physical(_physical(seed))
        third, final = _physical(prior), _physical(_physical(prior))
        expected = tuple(int(x) for x in str(final)[::-1][130:136])
        prior_digits = tuple(int(x) for x in str(prior)[::-1])
        with FiveReverseTerm(seed, 4, max_steps=4, max_state_bits=8192) as term:
            adapter, source, scratch = _source(term)
            pair = issue_reblocked_wake_pair(adapter, source, 130, 6, scratch)
            assert pair is not None
            assert pair.source is source and (pair.source_clock, pair.target_clock) == (
                2,
                4,
            )
            assert pair.source_width == len(str(prior))
            assert pair.first_width == len(str(third))
            assert pair.terminal_width == len(str(final))
            assert pair.low_trim == 1 and pair.clearance == 23
            assert pair.inlet == prior_digits[129:131]
            assert pair.outlet == prior_digits[135:137]
            assert pair.high_face == tuple(int(x) for x in str(prior)[:4])
            assert tuple(stage.digit for stage in pair.stages) == expected
            assert (
                term.resource_ledger.counters[
                    keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS
                ]
                == len(FIVE_PADDED_EDGE) + 26 + 4 + 6 + 10
            )
            assert (
                term.resource_ledger.counters[keys.REFLECTED_STRIP_ORDERED_STAGE_CELLS]
                == 14
            )
            assert (
                term.resource_ledger.counters[FIVE_REVERSE_PREFIX_PORT_COMPOSITIONS]
                == 4
            )
            assert _physical(first) == prior
            monkeypatch.setattr(
                FiveReverseTerm,
                "_next",
                _unexpected_evaluation,
            )
            assert term.read_digit_band(130, 6) == expected
            assert not term.has_cached_endpoint()
            outputs.append(expected)
    assert outputs[0] != outputs[1]


def test_reblocked_pair_matches_varied_physical_sources() -> None:
    import random

    randomizer = random.Random(2907)
    for _ in range(40):
        high = str(randomizer.randrange(10, 100))
        middle = "".join(str(randomizer.randrange(10)) for _ in range(30))
        seed = int(
            high
            + middle
            + "0792"
            + "33333"
            + str(FIVE_PADDED_LOW_SUFFIX).zfill(len(FIVE_PADDED_EDGE))
        )
        pair = _physical(_physical(seed))
        final = _physical(_physical(pair))
        for start in (21, 27, 35):
            with FiveReverseTerm(seed, 4, max_steps=4, max_state_bits=1024) as term:
                assert term.read_digit_band(start, 4) == tuple(
                    int(x) for x in str(final)[::-1][start : start + 4]
                )
                assert not term.has_cached_endpoint()


def test_reblocked_pair_rejects_unfunded_incomplete_or_changed_inputs(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import replace
    from typing import Any

    from number_compiler.sequences.five_reverse import indexed_wake
    from number_compiler.sequences.five_reverse.indexed_wake import (
        issue_reblocked_wake_pair,
    )

    seed = _seed("0")
    with FiveReverseTerm(
        seed, 4, max_steps=4, max_state_bits=8192, max_context_nodes=1
    ) as term:
        adapter, source, scratch = _source(term)
        assert issue_reblocked_wake_pair(adapter, source, 130, 6, scratch) is None
        assert (
            term.resource_ledger.counters.get(
                keys.REFLECTED_STRIP_CONTACT_SOURCE_DIGITS, 0
            )
            == 0
        )
    with FiveReverseTerm(seed, 4, max_steps=4, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert (
            issue_reblocked_wake_pair(adapter, source, len(str(seed)) - 1, 1, scratch)
            is None
        )
        original = cast(
            Callable[..., Any],
            private_test_attribute(indexed_wake, "_issue_initial_pair"),
        )

        def changed_halo(*args: object) -> object:
            prior = original(*args)
            assert prior is not None
            return replace(prior, high_halo=(9,) + prior.high_halo[1:])

        monkeypatch.setattr(indexed_wake, "_issue_initial_pair", changed_halo)
        with pytest.raises(ValueError, match="high halo"):
            issue_reblocked_wake_pair(adapter, source, 130, 6, scratch)
        term.generation = 6
        with pytest.raises(ValueError, match="binding changed"):
            issue_reblocked_wake_pair(adapter, source, 130, 6, scratch)
        term.generation = 4


def test_reblocked_pair_refuses_exhausted_clearance_and_wrong_phase(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.five_reverse import indexed_wake
    from number_compiler.sequences.five_reverse.indexed_wake import (
        issue_reblocked_wake_pair,
    )

    low = "512966670" + "3" + "2970" * 24 + "0" + "1" * 25
    low += ("7" + "33516483" * 50)[::-1]
    with FiveReverseTerm(int(low[::-1]), 4, max_steps=4, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert issue_reblocked_wake_pair(adapter, source, 130, 6, scratch) is None
        assert not term.has_cached_endpoint()
    seed = _seed("0")
    with FiveReverseTerm(seed, 4, max_steps=4, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        phases = FIVE_PADDED_EDGE_PHASES
        monkeypatch.setattr(
            indexed_wake,
            "FIVE_PADDED_EDGE_PHASES",
            (phases[0], (1, *phases[1][1:]), *phases[2:]),
        )
        with pytest.raises(ArithmeticError, match="physical crop"):
            issue_reblocked_wake_pair(adapter, source, 130, 6, scratch)
    with FiveReverseTerm(seed, 6, max_steps=6, max_state_bits=8192) as term:
        adapter, source, scratch = _source(term)
        assert issue_reblocked_wake_pair(adapter, source, 130, 6, scratch) is None

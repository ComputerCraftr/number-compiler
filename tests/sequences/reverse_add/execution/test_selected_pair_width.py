"""Selected width changes from ordered source ports and literal decimal controls."""

from __future__ import annotations

from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_ordered_gram import (
    Q19OrderedGramAction,
)
from number_compiler.sequences.reverse_add.execution.selected_pair_width import (
    selected_pair_width,
    selected_pair_width_from_source,
)
from tests.support.private_attributes import private_test_attribute


def literal_births(seed: int, horizon: int) -> tuple[int, ...]:
    births: list[int] = []
    for _ in range(horizon):
        source_width = len(str(seed))
        seed += int(str(seed)[::-1])
        births.append(len(str(seed)) - source_width)
    return tuple(births)


def gram_pair(symbol: int) -> Q19OrderedGramAction:
    atom = Q19OrderedGramAction.atom(symbol, 1, 1_000_000_007, 3)
    return atom.then(atom)


def test_equal_current_gram_does_not_authenticate_successor() -> None:
    # Both source pair fields are LT/LT, with the same ordered inlet and
    # outlet action. Their exact next pair fields land on opposite reset sides.
    assert gram_pair(4) == gram_pair(5)
    assert 40 + int(str(40)[::-1]) == 44
    assert 50 + int(str(50)[::-1]) == 55
    assert gram_pair(8) != gram_pair(10)
    assert (1 + int("01"[::-1])) == 11
    assert (1 + int(str(1)[::-1])) == 2


@pytest.mark.parametrize("seed", [0, 1, 10, 19, 40, 50, 59, 196, 599, 999, 10001])
def test_two_step_selected_births_match_literal_without_images(seed: int) -> None:
    births = literal_births(seed, 2)
    for horizon in range(3):
        for required in range(4):
            for forbidden in range(4):
                if required & forbidden:
                    continue
                demand = LucasPhaseDemand(horizon, required, forbidden)
                expected = (
                    sum(births[t] for t in range(horizon) if demand.contains(t)) % 9
                )
                for channel in WidthChannel:
                    with patch.object(
                        ReverseSourceImageWorkspace,
                        "_demanded_image",
                        side_effect=AssertionError(
                            "selected width opened a child image"
                        ),
                    ):
                        got = selected_pair_width(
                            seed,
                            demand,
                            channel,
                            max_steps=2,
                            max_state_bits=1024,
                        )
                    assert got.residue_mod9 == (
                        0 if channel is WidthChannel.SHRINK else expected
                    )
                    assert got.physical_post_admission_steps == 0


def test_two_step_ports_keep_birth_alignment_and_retire_cleanly() -> None:
    rng = Random(1902)
    for _ in range(120):
        seed = rng.randrange(10**12)
        demand = LucasPhaseDemand(2, 1, 0)
        ledger = ResourceLedger()
        source = ReverseSourceImageWorkspace(ledger, seed, 2)
        try:
            with patch.object(
                ReverseSourceImageWorkspace,
                "_demanded_image",
                side_effect=AssertionError("opened a child image"),
            ):
                result = selected_pair_width_from_source(
                    source, demand, WidthChannel.BIRTH, max_steps=2
                )
            assert result.residue_mod9 == literal_births(seed, 2)[1]
            assert result.source_port_layers == 2
            assert source.adapter.published_ports is not None
            assert source.adapter.published_ports.ledger is ledger
            assert private_test_attribute(source, "_image") is None
        finally:
            source.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_selected_width_refuses_unissued_successor_and_mutated_source() -> None:
    demand = LucasPhaseDemand(3, 0, 0)
    assert (
        selected_pair_width(
            196, demand, WidthChannel.BIRTH, max_steps=8, max_state_bits=128
        ).residue_mod9
        is None
    )
    assert (
        selected_pair_width(
            196,
            LucasPhaseDemand(2),
            WidthChannel.BIRTH,
            max_steps=1,
            max_state_bits=128,
        ).residue_mod9
        is None
    )
    assert (
        selected_pair_width(
            196, LucasPhaseDemand(1), WidthChannel.BIRTH, max_steps=2, max_state_bits=2
        ).residue_mod9
        is None
    )
    assert (
        selected_pair_width(
            196,
            LucasPhaseDemand(10**100, 5, 16),
            WidthChannel.SHRINK,
            max_steps=0,
            max_state_bits=128,
        ).residue_mod9
        == 0
    )
    horizon = 10**100
    forbidden_high = ((1 << (horizon - 1).bit_length()) - 1) & ~1
    selected = LucasPhaseDemand(horizon, 0, forbidden_high)
    result = selected_pair_width(
        599, selected, WidthChannel.BIRTH, max_steps=2, max_state_bits=128
    )
    assert result.residue_mod9 == sum(literal_births(599, 2))
    assert result.source_port_layers == 2

    ledger = ResourceLedger()
    source = ReverseSourceImageWorkspace(ledger, 599, 2)
    try:
        source.steps = 1
        with pytest.raises(ValueError, match="binding"):
            selected_pair_width_from_source(
                source, LucasPhaseDemand(2), WidthChannel.BIRTH, max_steps=2
            )
        source.steps = 2
    finally:
        source.dispose()


def test_clipped_lucas_selection_uses_two_physical_ports() -> None:
    demand = LucasPhaseDemand(3, required=1)
    result = selected_pair_width(
        599, demand, WidthChannel.BIRTH, max_steps=2, max_state_bits=128
    )
    assert result.residue_mod9 == literal_births(599, 2)[1]
    assert result.source_port_layers == 2


@pytest.mark.parametrize("word_name", ["U", "V", "UV", "VU"])
def test_uv_guarded_nine_tick_width_matches_literal(word_name: str) -> None:
    from tests.sequences.reverse_add.support.q19_tiles import U, V, physical_seed

    words = {"U": U, "V": V, "UV": U + V, "VU": V + U}
    seed = int(physical_seed(words[word_name]))
    births = literal_births(seed, 10)
    assert births[:9] == (1, 0, 1, 0, 1, 0, 1, 0, 1)
    for horizon in (3, 5, 9):
        for required, forbidden in ((0, 0), (1, 0), (0, 2), (4, 1)):
            demand = LucasPhaseDemand(horizon, required, forbidden)
            expected = sum(births[t] for t in range(horizon) if demand.contains(t)) % 9
            with patch.object(
                ReverseSourceImageWorkspace,
                "_demanded_image",
                side_effect=AssertionError("physical image opened"),
            ):
                result = selected_pair_width(
                    seed, demand, WidthChannel.BIRTH, max_steps=9, max_state_bits=2048
                )
            assert result.residue_mod9 == expected
            assert result.physical_post_admission_steps == 0
    # A tenth physical transition is outside the theorem, even if it happens
    # to agree on this source; an unselected tenth tick remains admissible.
    assert (
        selected_pair_width(
            seed,
            LucasPhaseDemand(10),
            WidthChannel.BIRTH,
            max_steps=9,
            max_state_bits=2048,
        ).residue_mod9
        is None
    )
    huge = 10**100
    forbidden = ((1 << (huge - 1).bit_length()) - 1) & ~7
    result = selected_pair_width(
        seed,
        LucasPhaseDemand(huge, forbidden=forbidden),
        WidthChannel.BIRTH,
        max_steps=9,
        max_state_bits=2048,
    )
    assert result.residue_mod9 == 4


def test_uv_selected_width_rejects_changed_source() -> None:
    from tests.sequences.reverse_add.support.q19_tiles import U, physical_seed

    original = physical_seed(U)
    changed = original[:12] + ("0" if original[12] != "0" else "1") + original[13:]
    result = selected_pair_width(
        int(changed),
        LucasPhaseDemand(9),
        WidthChannel.BIRTH,
        max_steps=9,
        max_state_bits=2048,
    )
    assert result.residue_mod9 is None


def test_uv_selected_width_keeps_action_and_step_budget() -> None:
    from tests.sequences.reverse_add.support.q19_tiles import U, physical_seed

    seed = int(physical_seed(U))
    demand = LucasPhaseDemand(9)
    blocked = selected_pair_width(
        seed, demand, WidthChannel.BIRTH, max_steps=8, max_state_bits=2048
    )
    assert blocked.residue_mod9 is None
    assert blocked.reason == "source width action exceeds its step budget"
    source = ReverseSourceImageWorkspace(ResourceLedger(), seed, 8)
    try:
        with pytest.raises(ValueError, match="exceeds its source action"):
            selected_pair_width_from_source(
                source, demand, WidthChannel.BIRTH, max_steps=9
            )
    finally:
        source.dispose()


@pytest.mark.parametrize(
    "seed,prime_resets",
    [(25873062, True), (196, False), (int("4" * 16 + "5" * 16), False)],
)
def test_selected_width_reuses_only_issued_reset_summaries(
    seed: int, prime_resets: bool
) -> None:
    from contextlib import nullcontext

    from number_compiler.sequences.reverse_add.carry_boundary.source_ports import (
        SourceCarryPorts,
    )

    samples: list[tuple[int | None, int, int]] = []
    for enabled in (False, True):
        ledger = ResourceLedger()
        workspace = ReverseSourceImageWorkspace(ledger, seed, 2, base=10)
        try:
            ports = workspace.boundary_source_ports()
            assert ports.terminal in (0, 1)
            # These are real, charged first-layer window demands, not an
            # assumed reset or a materialized source/carry row.
            if prime_resets:
                for position in range(ports.width):
                    ports.range_transfer(1, position, position + 1)
            before = ledger.counters.get("reverse_source_ports_source_reads", 0)
            context = (
                nullcontext()
                if enabled
                else patch.object(
                    SourceCarryPorts, "_cached_local_second_pair", return_value=None
                )
            )
            with context:
                result = selected_pair_width_from_source(
                    workspace,
                    LucasPhaseDemand(2, 1, 0),
                    WidthChannel.BIRTH,
                    max_steps=2,
                )
            samples.append(
                (
                    result.residue_mod9,
                    ledger.counters.get("reverse_source_ports_source_reads", 0)
                    - before,
                    result.physical_post_admission_steps,
                )
            )
        finally:
            workspace.dispose()
            assert ledger.nodes == ledger.entries == 0
    expected = literal_births(seed, 2)[1]
    assert samples[0][0] == expected
    if prime_resets:
        assert samples == [(expected, 8, 0), (expected, 6, 0)]
    else:
        assert samples[0] == samples[1]

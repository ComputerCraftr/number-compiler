"""Selected physical width changes from the admitted 2rev10 source."""

from random import Random

import pytest

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.sequences.double_reverse.selected_width import selected_c0_width
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    PHYSICAL_GROWTH_CYCLES,
)
from number_compiler.sequences.double_reverse.temporal_mixed_adic_consumer import (
    certified_edge_action,
    source_entry,
)


def literal(
    seed: int, horizon: int, required: int, forbidden: int, channel: WidthChannel
) -> int:
    width = len(str(seed))
    answer = 0
    for index in range(horizon):
        seed = 2 * int(str(seed)[::-1])
        next_width = len(str(seed))
        delta = next_width - width
        width = next_width
        if index & required == required and not index & forbidden:
            answer += (
                delta
                if channel is WidthChannel.WIDTH
                else max(0, delta)
                if channel is WidthChannel.BIRTH
                else max(0, -delta)
            )
    return answer % 9


def selected(
    seed: int,
    horizon: int,
    required: int,
    forbidden: int,
    channel: WidthChannel,
    *,
    max_steps: int = 64,
) -> SelectedWidth:
    return selected_c0_width(
        seed,
        LucasPhaseDemand(horizon, required, forbidden),
        channel,
        max_steps=max_steps,
        max_state_bits=4096,
    )


def test_checked_physical_phase_word_matches_all_inward_edges() -> None:
    assert PHYSICAL_GROWTH_CYCLES == (
        (1, 0, 0, 1),
        (0, 0, 1, 1),
        (0, 1, 1, 0),
        (1, 1, 0, 0),
    )
    assert len(certified_edge_action()) == 9
    entry = source_entry(196)
    assert entry is not None
    assert entry.generation == 16


@pytest.mark.parametrize("channel", list(WidthChannel))
def test_selected_width_matches_literal_evolution_for_heterogeneous_sources(
    channel: WidthChannel,
) -> None:
    rng = Random(306)
    for case in range(140):
        seed = 1 if case % 7 == 0 else rng.randrange(1, 10**18)
        horizon = rng.randrange(65, 220)
        required = rng.randrange(256)
        forbidden = rng.randrange(256) & ~required
        actual = selected(seed, horizon, required, forbidden, channel)
        if actual.residue_mod9 is not None:
            assert actual.residue_mod9 == literal(
                seed, horizon, required, forbidden, channel
            )
            assert actual.physical_post_admission_steps == 0


def test_seed_196_long_birth_matches_independent_literal() -> None:
    actual = selected(196, 4096, 5, 16, WidthChannel.BIRTH)
    assert actual.residue_mod9 == literal(196, 4096, 5, 16, WidthChannel.BIRTH)
    assert actual.physical_admission_steps == 16
    assert actual.physical_admission_digits is not None
    assert actual.physical_admission_digits > 16
    assert actual.physical_post_admission_steps == 0


def test_huge_first_seed_uses_source_phase_and_demand_contraction() -> None:
    actual = selected(1, 10**100, 5, 16, WidthChannel.WIDTH)
    assert actual.residue_mod9 == 4
    assert actual.physical_admission_steps == 9
    assert actual.physical_admission_digits is not None
    assert actual.physical_admission_digits > 9
    assert actual.physical_post_admission_steps == 0


def test_trim_and_admission_guards() -> None:
    # Reversal of 120 contracts first, and source entry has not yet occurred.
    for channel in WidthChannel:
        answer = selected(120, 1, 0, 0, channel, max_steps=1)
        assert answer.residue_mod9 == literal(120, 1, 0, 0, channel)
    refused = selected(1, 100, 0, 0, WidthChannel.WIDTH, max_steps=2)
    assert refused.residue_mod9 is None
    assert refused.physical_admission_steps == 2
    assert refused.physical_admission_digits == 2
    assert selected(0, 10**100, 0, 0, WidthChannel.SHRINK).residue_mod9 == 0
    assert selected(1, 0, 0, 0, WidthChannel.WIDTH).residue_mod9 == 0
    with pytest.raises(ValueError):
        LucasPhaseDemand(100, 1, 1)


def test_changed_growth_action_refuses_instead_of_returning_a_residue(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    forged: list[tuple[int, ...]] = list(PHYSICAL_GROWTH_CYCLES)
    forged[1] = (1, 0, 0, 1)
    entry = source_entry(196)
    assert entry is not None
    forged[entry.phase] = tuple(1 - x for x in forged[entry.phase])
    monkeypatch.setattr(
        "number_compiler.sequences.double_reverse.temporal_mixed_adic_consumer.PHYSICAL_GROWTH_CYCLES",
        tuple(forged),
    )
    with pytest.raises(PermissionError, match="physical growth word"):
        selected(196, 100, 0, 0, WidthChannel.WIDTH)

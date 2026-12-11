"""Existing fixed-pitch action admission from an actual source grammar."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.automata.padded_front import PaddedFrontLaw
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.padded_collision import padded_cell
from number_compiler.sequences.five_reverse.padded_edge import five_padded_cell


@pytest.mark.parametrize("multiplier", (2, 5))
def test_astronomical_fixed_train(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    law = PaddedFrontLaw(
        padded_cell if multiplier == 2 else five_padded_cell,
        bytes(map(int, "51666648" if multiplier == 2 else "84615")),
    )
    pitch = 258 if multiplier == 2 else 259
    word = bytes(range(9, -1, -1))
    block = law.station + b"\x03" * (pitch - len(law.station))
    raw = word + b"\x03" * 22 + block * 12
    ledger = ResourceLedger()
    owner = ledger.register("front-source-test", "temporary_work")
    small = law.issue(raw, 0, len(raw), ledger, owner)
    assert small is not None and small.repeated is not None
    arena = SLPArena()
    head = arena.concat(arena.word(word), arena.repeat(arena.terminal(3), 22))
    packet = arena.concat(
        arena.word(law.station),
        arena.repeat(arena.terminal(3), pitch - len(law.station)),
    )
    n = 1 << 4096
    root = arena.concat(head, arena.repeat(packet, n))

    def forbid(*args: object, **kwargs: object) -> None:
        raise AssertionError("expanded a repeated source grammar")

    monkeypatch.setattr(SLPArena, "materialize", forbid)
    huge = law.issue_repeated_slp(arena, root, ledger, owner)
    assert huge is not None and huge.station_count == n
    assert huge.repeated is not None
    assert huge.retained_nodes == small.retained_nodes
    assert huge.repeated.crossings == small.repeated.crossings
    assert huge.repeated.gaps == small.repeated.gaps
    j = n - 1
    t = (32 + pitch * j - 10) // 2 + 1
    period, entry = small.repeated.period, small.repeated.entry
    short_j = entry + (j - entry) % period
    short_t = (32 + pitch * short_j - 10) // 2 + 1
    assert law.read(huge, t, 2 * t, 10, ledger) == law.read(
        small, short_t, 2 * short_t, 10, ledger
    )
    bad = arena.concat(
        arena.word(law.station),
        arena.repeat(arena.terminal(4), pitch - len(law.station)),
    )
    assert (
        law.issue_repeated_slp(
            arena, arena.concat(head, arena.repeat(bad, n)), ledger, owner
        )
        is None
    )
    ledger.release(owner, entries=2, nodes=huge.retained_nodes + small.retained_nodes)
    assert ledger.nodes == ledger.entries == 0

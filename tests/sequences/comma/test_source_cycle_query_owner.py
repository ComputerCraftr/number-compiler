"""Exercise the installed source-cycle owner and its revocable approval."""

from types import MappingProxyType

import pytest

from number_compiler.sequences.comma import source_cycle_store
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm


def test_cycle_owner_prefix_clock_and_revocation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    owner = RankFreeCommaTerm(1940)
    assert owner.materialize() == 100003
    clock = owner.clock()
    assert clock["represented_transitions"] == 1939
    assert tuple(
        clock[key]
        for key in (
            "writer_source",
            "writer_first_stop",
            "writer_stop_steps",
            "writer_cut_steps",
            "writer_elapsed_decades",
            "writer_stop_exponent",
            "writer_fork_digit",
        )
    ) == (20, 19999999918, 412987858, 1939, 5, 10, 2)
    monkeypatch.setattr(
        source_cycle_store, "_CYCLE_RELEASES", MappingProxyType(dict[str, object]())
    )
    with pytest.raises(PermissionError, match="lost its native approval"):
        owner.materialize()
    owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0

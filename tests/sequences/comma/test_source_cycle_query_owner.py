"""Source-cycle owner integration without granting a production registration."""

from collections.abc import Callable
from types import MappingProxyType

import pytest

from number_compiler.sequences.comma import source_cycle_store
from number_compiler.sequences.comma.kernel_admission import (
    KERNEL_RELEASE_SCOPE,
    KernelInstanceAdmission,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_candidate import SourceCycleCandidate
from number_compiler.sequences.comma.source_descriptor_candidate import (
    RoundRecipeCandidate,
)
from tests.sequences.comma.test_source_cycle_store import _prefix_record


def test_cycle_owner_prefix_clock_and_revocation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    digest = "0" * 64
    admission = KernelInstanceAdmission(
        digest,
        source_cycle_store.SOURCE_CYCLE_SESSION,
        source_cycle_store.SOURCE_CYCLE_THEOREM,
        source_cycle_store.SOURCE_CYCLE_CONTRACT,
        source_cycle_store.SOURCE_CYCLE_CLAIMS,
        KERNEL_RELEASE_SCOPE,
    )
    monkeypatch.setattr(
        source_cycle_store, "_CYCLE_RELEASES", MappingProxyType({digest: admission})
    )
    empty = MappingProxyType({})
    artifact = source_cycle_store.SourceCycleRelease(
        SourceCycleCandidate((), digest),
        RoundRecipeCandidate(empty, empty, digest),
        empty,
        (),
        source_cycle_store._parse_prefix(_prefix_record()),
        digest,
    )

    def load(
        *, charge_work: Callable[[int], None]
    ) -> source_cycle_store.SourceCycleRelease:
        charge_work(1)
        return artifact

    monkeypatch.setattr(source_cycle_store, "load_registered_source_cycle", load)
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
    monkeypatch.setattr(source_cycle_store, "_CYCLE_RELEASES", MappingProxyType({}))
    with pytest.raises(PermissionError, match="lost its native approval"):
        owner.materialize()
    owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0

"""Demanded block accounting and fail-closed indexed source-cycle admission."""

from __future__ import annotations

from hashlib import sha256
from importlib.resources import files
from pathlib import Path

import pytest

from devtools.checks.comma_source_cycle_index import (
    derive_source_cycle_index,
    verify_source_cycle_native_export,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.resources.temporal_diagnostics import (
    collect_temporal_diagnostics_snapshot,
)
from number_compiler.sequences.comma import source_cycle_store as cycle
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_index import (
    INDEX_ASSET,
    INDEX_DIRECTORY_OFFSET,
    INDEX_ROUND,
    INDEX_SHA256,
    SourceCycleIndex,
    decode_source_cycle_index,
)
from number_compiler.sequences.comma.source_descriptor_candidate import SectorKey

_START_ROUND: SectorKey = (5, ("Entry", 1, 0, 3))
_DIGEST = "3729d457bd0e07952f1bee8d5366bb21bbcc33560b224f71f075445fac4722dc"


def _ignore(_amount: int) -> None:
    pass


@pytest.fixture
def artifact(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[Path, Path, SourceCycleIndex]:
    package = files("number_compiler")
    raw = tmp_path / cycle.SOURCE_CYCLE_ASSET
    raw.parent.mkdir()
    raw.write_bytes(package.joinpath(cycle.SOURCE_CYCLE_ASSET).read_bytes())
    index = tmp_path / INDEX_ASSET
    data = package.joinpath(INDEX_ASSET).read_bytes()
    index.write_bytes(data)
    monkeypatch.setattr(cycle, "files", lambda _: tmp_path)
    return raw, index, decode_source_cycle_index(data, _DIGEST)


def test_index_regenerated_by_the_native_export_gate(
    artifact: tuple[Path, Path, SourceCycleIndex], tmp_path: Path
) -> None:
    raw, index, _ = artifact
    export = tmp_path / "native/comma"
    export.mkdir(parents=True)
    (export / "source-cycle-v4.json").write_bytes(raw.read_bytes())
    derived = derive_source_cycle_index(raw.read_bytes())
    assert derived == index.read_bytes()
    assert sha256(derived).hexdigest() == INDEX_SHA256
    assert verify_source_cycle_native_export(export.parent, raw) == _DIGEST
    index.write_bytes(derived[:-1] + bytes((derived[-1] ^ 1,)))
    with pytest.raises(PermissionError, match="index digest"):
        verify_source_cycle_native_export(export.parent, raw)


@pytest.mark.parametrize(
    ("index", "rounds", "prefixes"), ((1, 0, 1), (20000, 2, 0), (412987860, 6, 0))
)
def test_cold_query_reads_only_demanded_blocks(
    index: int, rounds: int, prefixes: int
) -> None:
    eager = cycle.load_registered_source_cycle(charge_work=_ignore)
    actual = RankFreeCommaTerm(index, shared_cache=False)
    try:
        before = collect_temporal_diagnostics_snapshot(actual.ledger).comma
        assert before.index_read_bytes is before.writer_completions is None
        assert actual.materialize() == eager.nth(
            index - 1, charge_work=_ignore, charge_bits=_ignore
        )
        cold = collect_temporal_diagnostics_snapshot(actual.ledger).comma
        assert cold.index_read_bytes == len(
            files("number_compiler").joinpath(INDEX_ASSET).read_bytes()
        )
        assert cold.index_round_decodes == rounds
        assert cold.index_prefix_decodes == prefixes
        assert cold.index_cycle_decodes == 0
        assert cold.index_block_read_bytes is not None
        assert 0 < cold.index_block_read_bytes < 4_000
        assert cold.writer_completions == 1 and cold.resolved_value_hits == 0
        assert tuple(actual.iter_digits()) == tuple(
            map(int, str(actual.materialize())[::-1])
        )
        warm = collect_temporal_diagnostics_snapshot(actual.ledger).comma
        assert warm.index_block_read_bytes == cold.index_block_read_bytes
        assert warm.writer_completions == 1 and warm.resolved_value_hits == 2
    finally:
        actual.close()
    assert actual.ledger.nodes == actual.ledger.entries == 0


def test_repeat_and_shared_block_hits_and_cache_generation() -> None:
    clear_process_cache()
    first = cycle.SourceCycleStore(ResourceLedger())
    second = cycle.SourceCycleStore(ResourceLedger())
    try:
        initial = first.load_registered(charge_work=_ignore)
        assert initial.nth(19999, charge_work=_ignore, charge_bits=_ignore) == 1039404
        assert initial.nth(20000, charge_work=_ignore, charge_bits=_ignore) > 1039404
        assert first.ledger.counters[keys.COMMA_INDEX_ROUND_DECODES] == 2
        assert first.ledger.counters[keys.COMMA_INDEX_ROUND_HITS] == 2
        later = second.load_registered(charge_work=_ignore)
        assert later.nth(19999, charge_work=_ignore, charge_bits=_ignore) == 1039404
        assert second.ledger.counters[keys.COMMA_INDEX_SHARED_BLOCK_HITS] == 2
        assert second.ledger.counters[keys.COMMA_INDEX_BLOCK_READ_BYTES] == 0
        clear_process_cache()
        with pytest.raises(PermissionError, match="stale source-cycle"):
            initial.require_active()
        with pytest.raises(PermissionError, match="stale source-cycle"):
            later.nth(0, charge_work=_ignore, charge_bits=_ignore)
    finally:
        first.close()
        second.close()
        clear_process_cache()


@pytest.mark.parametrize(
    "damage", ("index", "missing-index", "wrong", "swapped", "truncated", "missing")
)
def test_demanded_mutations_fail_closed(
    artifact: tuple[Path, Path, SourceCycleIndex], damage: str
) -> None:
    raw, directory, admitted = artifact
    if damage == "index":
        directory.write_bytes(b"x" + admitted.data[1:])
    elif damage == "missing-index":
        directory.unlink()
    elif damage == "missing":
        raw.unlink()
    else:
        content = raw.read_bytes()
        block = admitted.locate_round(_START_ROUND)
        if damage == "truncated":
            raw.write_bytes(content[:-1])
        else:
            if damage == "wrong":
                replacement = (
                    b"x" + content[block.offset + 1 : block.offset + block.size]
                )
            else:
                source = next(
                    offset
                    for *_, offset, size, _nodes, _digest in INDEX_ROUND.iter_unpack(
                        admitted.data[INDEX_DIRECTORY_OFFSET:]
                    )
                    if size == block.size and offset != block.offset
                )
                replacement = content[source : source + block.size]
            raw.write_bytes(
                content[: block.offset]
                + replacement
                + content[block.offset + block.size :]
            )
    owner = RankFreeCommaTerm(20000)
    try:
        with pytest.raises(PermissionError, match="source-cycle"):
            owner.materialize()
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_untouched_block_is_not_read_and_warm_snapshot_cannot_authorize_modified_file(
    artifact: tuple[Path, Path, SourceCycleIndex],
) -> None:
    raw, _, admitted = artifact
    clear_process_cache()
    old = RankFreeCommaTerm(20000)
    try:
        assert old.materialize() == 1039404
        block = admitted.locate_round(_START_ROUND)
        content = raw.read_bytes()
        raw.write_bytes(content[: block.offset] + b"x" + content[block.offset + 1 :])
        prefix = RankFreeCommaTerm(1)
        try:
            assert prefix.materialize() == 20
        finally:
            prefix.close()
        new = RankFreeCommaTerm(20000)
        try:
            with pytest.raises(PermissionError, match="proof-bound digest"):
                new.materialize()
        finally:
            new.close()
    finally:
        old.close()
        clear_process_cache()


def test_index_budget_reserves_before_admission_and_round_budget_refuses_cleanly() -> (
    None
):
    for cap in (1, 8192):
        owner = RankFreeCommaTerm(20000, max_states=cap, shared_cache=False)
        try:
            with pytest.raises(BlockContextBudgetExceeded):
                owner.materialize()
        finally:
            owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0


def test_reset_revokes_memoized_value_and_open_digit_stream() -> None:
    owner = RankFreeCommaTerm(20000)
    stream = owner.iter_digits()
    try:
        assert next(stream) == 4
        clear_process_cache()
        with pytest.raises(ValueError, match="stale comma stream"):
            next(stream)
        with pytest.raises(PermissionError, match="stale source-cycle lease"):
            owner.materialize()
        fresh = RankFreeCommaTerm(20000)
        try:
            assert fresh.materialize() == 1039404
        finally:
            fresh.close()
    finally:
        stream.close()
        owner.close()
        clear_process_cache()
    assert owner.ledger.nodes == owner.ledger.entries == 0

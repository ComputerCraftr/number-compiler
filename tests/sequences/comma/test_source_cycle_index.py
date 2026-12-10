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
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.resources.process_cache import clear_process_cache
from number_compiler.resources.temporal_diagnostics import (
    collect_temporal_diagnostics_snapshot,
)
from number_compiler.sequences.comma import indexed_source_cycle
from number_compiler.sequences.comma import source_cycle_store as cycle
from number_compiler.sequences.comma.crt_prepared_index import PREPARED_ASSET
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
from number_compiler.sequences.comma.weighted_index_locator import ORIGIN_INDEX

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
    (tmp_path / PREPARED_ASSET).write_bytes(
        package.joinpath(PREPARED_ASSET).read_bytes()
    )

    def package_files(_package: str) -> Path:
        return tmp_path

    monkeypatch.setattr(cycle, "files", package_files)
    monkeypatch.setattr(indexed_source_cycle, "files", package_files)
    return raw, index, decode_source_cycle_index(data, _DIGEST)


def test_index_regenerated_by_the_native_export_gate(
    artifact: tuple[Path, Path, SourceCycleIndex], tmp_path: Path
) -> None:
    raw, index, _ = artifact
    export = tmp_path / "native/comma"
    export.mkdir(parents=True)
    (export / "source-cycle-v4.json").write_bytes(raw.read_bytes())
    derived = derive_source_cycle_index(
        raw.read_bytes(), raw.with_suffix(".crt").read_bytes()
    )
    assert derived == index.read_bytes()
    assert sha256(derived).hexdigest() == INDEX_SHA256
    assert verify_source_cycle_native_export(export.parent, raw) == _DIGEST
    index.write_bytes(derived[:-1] + bytes((derived[-1] ^ 1,)))
    with pytest.raises(PermissionError, match="index digest"):
        verify_source_cycle_native_export(export.parent, raw)


def test_prepared_clock_identity_is_lazy_and_fail_closed(
    artifact: tuple[Path, Path, SourceCycleIndex], monkeypatch: pytest.MonkeyPatch
) -> None:
    raw, _index, _receipt = artifact
    prepared = raw.with_suffix(".crt")
    payload = prepared.read_bytes()
    prepared.write_bytes(payload[:-1] + bytes((payload[-1] ^ 1,)))
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        # A prefix-only query never reads the prepared CRT sidecar.
        assert owner.materialize() == 20
    finally:
        owner.close()
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", "1")
    owner = RankFreeCommaTerm(10**12, shared_cache=False)
    try:
        with pytest.raises(PermissionError, match="prepared CRT index digest"):
            owner.clock()
    finally:
        owner.close()


@pytest.mark.parametrize(
    ("index", "value", "max_round_decodes", "prefixes"),
    ((1, 20, 0, 1), (20_000, 1_039_404, 2, 0), (ORIGIN_INDEX, 19_999_999_999, 1, 0)),
)
def test_cold_query_reads_only_demanded_blocks(
    index: int, value: int, max_round_decodes: int, prefixes: int
) -> None:
    actual = RankFreeCommaTerm(index, shared_cache=False)
    try:
        before = collect_temporal_diagnostics_snapshot(actual.ledger).comma
        assert before.index_read_bytes is before.writer_completions is None
        assert actual.materialize() == value
        cold = collect_temporal_diagnostics_snapshot(actual.ledger).comma
        assert cold.index_read_bytes == len(
            files("number_compiler").joinpath(INDEX_ASSET).read_bytes()
        )
        assert cold.index_round_decodes is not None
        assert cold.index_round_decodes <= max_round_decodes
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
                directory_end = (
                    INDEX_DIRECTORY_OFFSET + admitted.rounds * INDEX_ROUND.size
                )
                source = next(
                    offset
                    for *_, offset, size, _nodes, _digest in INDEX_ROUND.iter_unpack(
                        admitted.data[INDEX_DIRECTORY_OFFSET:directory_end]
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


def test_fork_choices_use_one_authenticated_cycle_and_no_term_writer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.comma.arithmetic import comma_children

    def forbidden(*args: object, **kwargs: object) -> int:
        pytest.fail("fork query attempted the term writer")

    monkeypatch.setattr(cycle.SourceCycleLease, "nth", forbidden)
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        assert comma_children(19999999918) == (19999999999, 20000000000)
        expected = {1: 0, 2: 0, 3: 1, 314: 1, 315: 0, 316: 0}
        for fork, bit in expected.items():
            assert owner.branch(fork) == bit
        huge = 10**100 + 23
        assert owner.branch(huge) == owner.branch((huge - 1) % 314 + 1)
        counters = owner.ledger.counters
        assert counters[keys.COMMA_INDEX_CYCLE_DECODES] == 1
        assert counters[keys.COMMA_INDEX_BLOCK_READ_BYTES] > 0
        assert counters[keys.COMMA_INDEX_PREFIX_DECODES] == 0
        assert counters[keys.COMMA_INDEX_ROUND_DECODES] == 0
        assert keys.COMMA_WRITER_COMPLETIONS not in counters
        assert owner.certificate_status()["runtime_verified"] is True
        assert (
            owner.certificate_status()["proof_theorem_id"] == cycle.SOURCE_CYCLE_THEOREM
        )
    finally:
        owner.close()
    assert owner.ledger.entries == owner.ledger.nodes == 0


@pytest.mark.parametrize("index", [0, -1, True, 1.0])
def test_fork_rejects_bad_coordinates_without_admission(index: object) -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        with pytest.raises((TypeError, ValueError)):
            owner.branch(index)  # type: ignore[arg-type]
        assert keys.COMMA_INDEX_READ_BYTES not in owner.ledger.counters
    finally:
        owner.close()


def test_fork_rejects_tampered_cycle_and_revoked_owner(
    artifact: tuple[Path, Path, SourceCycleIndex],
) -> None:
    raw, _, index = artifact
    content = raw.read_bytes()
    offset = index.cycle.offset
    raw.write_bytes(content[:offset] + b"x" + content[offset + 1 :])
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        with pytest.raises(PermissionError, match="proof-bound digest"):
            owner.branch(1)
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_fork_budget_and_cache_revocation() -> None:
    limited = RankFreeCommaTerm(1, max_work=2, shared_cache=False)
    try:
        with pytest.raises((ValueError, BlockContextBudgetExceeded)):
            limited.branch(1)
    finally:
        limited.close()
    assert limited.ledger.nodes == limited.ledger.entries == 0

    clear_process_cache()
    owner = RankFreeCommaTerm(1)
    try:
        assert owner.branch(1) == 0
        clear_process_cache()
        with pytest.raises(PermissionError, match="stale source-cycle"):
            owner.branch(2)
    finally:
        owner.close()
        clear_process_cache()


def test_unregistered_source_refuses_at_the_requested_fork(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.comma import rankfree_query_owner

    monkeypatch.setattr(
        rankfree_query_owner, "registered_source_cycle_release", lambda: None
    )
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        with pytest.raises(UnresolvedSequenceTerm) as refusal:
            owner.branch(316)
        assert refusal.value.index == 316
        assert not owner.ledger.counters
    finally:
        owner.close()

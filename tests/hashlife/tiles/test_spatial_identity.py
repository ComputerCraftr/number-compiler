"""Cross-owner comparisons preserve exact directed tile structure."""

from dataclasses import replace

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.hashlife.tiles.spatial_identity import spatial_tile_identity
from number_compiler.hashlife.tiles.tiles import TileAlphabet, TileArena
from number_compiler.resources.ledger import ResourceLedger

_ALPHABET = TileAlphabet(3, 2, 2, 2, "binary", "1")


def test_spatial_identity_compares_content_without_sharing_handles() -> None:
    left, right = TileArena(ResourceLedger()), TileArena(ResourceLedger())
    a = left.intern_alphabet(_ALPHABET)
    right.intern_alphabet(replace(_ALPHABET, version="older"))
    b = right.intern_alphabet(_ALPHABET)
    with (
        left.leaf(a, 0) as zero,
        left.leaf(a, 1) as one,
        right.leaf(b, 1) as other_one,
        right.leaf(b, 0) as other_zero,
        left.join(zero.tile, one.tile) as first,
        right.join(other_zero.tile, other_one.tile) as second,
        right.join(other_one.tile, other_zero.tile) as backwards,
    ):
        identity = spatial_tile_identity(left, first.tile, FamilyId.COLLATZ)
        assert identity == spatial_tile_identity(right, second.tile, FamilyId.COLLATZ)
        assert identity != spatial_tile_identity(
            right, backwards.tile, FamilyId.COLLATZ
        )
        assert identity != spatial_tile_identity(
            right, second.tile, FamilyId.REVERSE_ADD
        )
        with pytest.raises(ValueError, match="different arena"):
            spatial_tile_identity(left, second.tile, FamilyId.COLLATZ)
    identity.validate()


def test_spatial_identity_checks_exact_structure_after_digest() -> None:
    arena = TileArena(ResourceLedger())
    alphabet = arena.intern_alphabet(_ALPHABET)
    with arena.leaf(alphabet, 0) as zero, arena.leaf(alphabet, 1) as one:
        first = spatial_tile_identity(arena, zero.tile, FamilyId.COLLATZ)
        second = spatial_tile_identity(arena, one.tile, FamilyId.COLLATZ)
        object.__setattr__(second, "digest", first.digest)
        assert hash(first) == hash(second)
        assert first != second


def test_spatial_identity_work_follows_the_retained_dag() -> None:
    ledger = ResourceLedger(max_nodes=300)
    arena = TileArena(ledger)
    alphabet = arena.intern_alphabet(_ALPHABET)
    current = arena.leaf(alphabet, 1)
    try:
        for _ in range(120):
            parent = arena.join(current.tile, current.tile)
            current.close()
            current = parent
        handle = current.tile
        assert arena.resolve(handle).width == 1 << 120
        assert len(arena.audit_snapshot().nodes) == 121
        before = (ledger.nodes, ledger.entries)
        identity = spatial_tile_identity(arena, handle, FamilyId.COLLATZ)
        identity.validate()
        assert (ledger.nodes, ledger.entries) == before
        ledger.max_nodes = ledger.nodes + 1
        with pytest.raises(BlockContextBudgetExceeded):
            spatial_tile_identity(arena, handle, FamilyId.COLLATZ)
        assert (ledger.nodes, ledger.entries) == before
    finally:
        current.close()
    with pytest.raises(ValueError, match="stale"):
        spatial_tile_identity(arena, handle, FamilyId.COLLATZ)

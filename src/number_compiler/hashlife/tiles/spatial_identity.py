"""Portable structural identities for authenticated, directed tiles."""

from __future__ import annotations

from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.semantic_identity import (
    SemanticIdentity,
    SemanticIdentityDomain,
    SemanticIdentityValidator,
)
from number_compiler.hashlife.tiles.tiles import TileArena, TileID
from number_compiler.resources.owned_memo import LedgerReservation

_DOMAIN = SemanticIdentityDomain.SPATIAL_TILE


def _unsigned(value: int) -> bytes:
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


def spatial_tile_identity(
    arena: TileArena, tile: TileID, family: FamilyId
) -> SemanticIdentity:
    """Copy one live tile as an owner-independent, exact structure DAG.

    Match identities by equality, which checks structure after the digest.
    The result owns its data and cannot be resolved as an arena handle. Work
    visits each reachable stored tile once. This shared layer keeps child
    order; a family can compare a proved canonical orientation separately.
    """
    if type(arena) is not TileArena or type(family) is not FamilyId:
        raise TypeError("spatial identity requires an exact tile arena and family")
    root = arena.resolve(tile)
    alphabet = arena.alphabet(root.alphabet)
    alphabet.__post_init__()
    domain = (
        _DOMAIN.value,
        family.value,
        alphabet.interpretation,
        alphabet.version,
        _unsigned(alphabet.symbol_count),
        _unsigned(alphabet.blank),
        _unsigned(alphabet.radix),
        _unsigned(alphabet.cell_bits),
    )
    # Geometry and activity extent are determined by the complete tree and
    # blank symbol. A large uniform tile does not need an expanded extent.
    validator = SemanticIdentityValidator()
    completed: dict[TileID, SemanticIdentity] = {}
    with LedgerReservation(arena.ledger, arena.lease_owner) as scratch:
        pending = [(tile, False)]
        while pending:
            handle, leaving = pending.pop()
            if handle in completed:
                continue
            record = arena.resolve(handle)
            if not leaving:
                arena.validate_record(record)
                scratch.reserve(entries=1, nodes=1)
                pending.append((handle, True))
                if record.left is not None and record.right is not None:
                    pending.extend(((record.right, False), (record.left, False)))
                continue
            behavior: tuple[object, ...]
            if record.left is not None and record.right is not None:
                behavior = ("pair", completed[record.left], completed[record.right])
            else:
                if record.symbol is None:
                    raise ValueError("spatial identity leaf lost its symbol")
                behavior = ("leaf", _unsigned(record.symbol))
            completed[handle] = SemanticIdentity.from_validator(
                _DOMAIN, behavior, validator
            )
        identity = SemanticIdentity.from_validator(
            _DOMAIN, (domain, completed[tile]), validator
        )
        validator.finish()
    return identity

"""Checked test access to source-owned powered-index receipts."""

from __future__ import annotations

from typing import cast

from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.resources.owned_memo import OwnedMemo
from number_compiler.sequences.comma.compressed_index_source import (
    CarryMap,
    GrammarIndexQuery,
)
from number_compiler.sequences.comma.crt_weighted_clock import CRTWeightedClock
from number_compiler.sequences.comma.grammar_entry_issuer import GrammarEntryCut
from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease


def lease(owner: RankFreeCommaTerm) -> SourceCycleLease:
    value: object = object.__getattribute__(owner, "_lease")
    if not isinstance(value, SourceCycleLease):
        raise AssertionError("term did not publish a source lease")
    return value


def grammar_query(owner: RankFreeCommaTerm) -> GrammarIndexQuery:
    value: object = object.__getattribute__(owner, "_grammar_query")
    if not isinstance(value, GrammarIndexQuery):
        raise AssertionError("term did not publish a grammar query")
    return value


def grammar_cut(owner: RankFreeCommaTerm) -> GrammarEntryCut:
    value: object = object.__getattribute__(owner, "_decimal_cut")
    if not isinstance(value, GrammarEntryCut):
        raise AssertionError("term did not publish a grammar Entry cut")
    return value


def unmaterialized(owner: RankFreeCommaTerm) -> bool:
    return object.__getattribute__(owner, "_value") is None


def scratch_owner(query: GrammarIndexQuery) -> int:
    value: object = object.__getattribute__(query, "_scratch")
    if type(value) is not int:
        raise AssertionError("grammar query has no scratch owner")
    return value


def carry_maps(query: GrammarIndexQuery) -> OwnedMemo[int, CarryMap]:
    value: object = object.__getattribute__(query, "_maps")
    if not isinstance(value, OwnedMemo):
        raise AssertionError("grammar query has no live carry memo")
    # The exact owner constructs this memo with integer node and CarryMap types.
    return cast(OwnedMemo[int, CarryMap], value)


def set_source_clock(
    source: IndexedSourceCycle, value: CRTWeightedClock | None
) -> None:
    object.__setattr__(source, "_weighted_clock", value)


def source_seal(source: IndexedSourceCycle) -> tuple[object, ...] | None:
    value: object = object.__getattribute__(source, "_weighted_seal")
    if value is not None and not is_object_tuple(value):
        raise AssertionError("source seal is not a tuple")
    return value


def set_source_seal(
    source: IndexedSourceCycle, value: tuple[object, ...] | None
) -> None:
    object.__setattr__(source, "_weighted_seal", value)


def source_reservation(source: IndexedSourceCycle) -> LedgerReservation:
    value: object = object.__getattribute__(source, "_weighted_reservation")
    if not isinstance(value, LedgerReservation):
        raise AssertionError("source has no weighted clock reservation")
    return value


def set_cut_clock(cut: GrammarEntryCut, value: CRTWeightedClock) -> None:
    issuer: object = object.__getattribute__(cut, "_issuer")
    object.__setattr__(issuer, "clock", value)


def clock_seal(
    source: IndexedSourceCycle, clock: CRTWeightedClock
) -> tuple[object, ...]:
    return source._clock_seal(clock)

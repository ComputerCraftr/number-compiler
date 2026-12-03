"""Exact endpoint identities and source-bound observation receipts for 2rev10."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.staircase_ring import StaircaseSource

    from .open_staircase import DoubleOpenStaircase
    from .padded_collision import PaddedContactSource


@dataclass(frozen=True, slots=True, eq=False)
class DoubleReverseSource:
    issuer: ArenaToken
    seed: int
    root: int
    translating_phase: int | None = None
    defect_edge: tuple[int, int, int, int] | None = None
    padded_contact: PaddedContactSource | None = None
    staircase: StaircaseSource | None = None
    open_staircase: DoubleOpenStaircase | None = None

    @property
    def has_guarded_band(self) -> bool:
        return (
            self.translating_phase is not None
            or self.defect_edge is not None
            or self.padded_contact is not None
            or self.staircase is not None
            or self.open_staircase is not None
        )


@dataclass(frozen=True, slots=True)
class DoubleReverseAction:
    steps: int

    def __post_init__(self) -> None:
        if type(self.steps) is not int or self.steps < 0:
            raise ValueError("double-reverse action requires nonnegative exact steps")


@dataclass(frozen=True, slots=True, eq=False)
class DoubleReverseImageSource:
    """Original endpoint authority, independent of observation receipts."""

    issuer: ArenaToken
    seed: int
    root: int


@dataclass(frozen=True, slots=True)
class DoubleReverseImage:
    issuer: ArenaToken
    source: DoubleReverseImageSource
    action: DoubleReverseAction
    root: int

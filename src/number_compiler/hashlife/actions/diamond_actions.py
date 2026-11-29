"""Scoped identity for the canonical tile ports."""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.scoped_handles import ArenaHandle


@dataclass(frozen=True, slots=True)
class PortSignatureID(ArenaHandle):
    """A scoped signature reference; composed domains are never multiplied."""

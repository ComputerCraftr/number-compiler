"""Independent chronological two-sided port oracle."""

from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockEffect, BoundarySide
from tests.support.semantic_oracles import scan_ports

if TYPE_CHECKING:
    pass


def oracle(
    effect: BlockEffect, values: Sequence[int], length: int, exponent: int
) -> list[int]:
    values = list(values) + [effect.blank] * (length - len(values))
    for _ in range(exponent):
        _, _, values = scan_ports(
            effect,
            values,
            effect.initial(BoundarySide.LEFT),
            effect.initial(BoundarySide.RIGHT),
        )
    return values

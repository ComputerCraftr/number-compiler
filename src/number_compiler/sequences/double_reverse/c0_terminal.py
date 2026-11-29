"""Read the terminal C0 border with two bounded physical cones."""

import os
import platform
import sys
from collections.abc import Callable
from contextlib import ExitStack
from typing import cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import ResourceLedger

from .boundary_cycles import CANDIDATE_COMPONENTS

TerminalBorder = tuple[int, int, int, int]


def terminal_border(
    seed: int,
    ticks: int,
    max_state_bits: int,
    max_nodes: int | None,
    max_cache_entries: int | None,
) -> TerminalBorder | None:
    """Project only width, two edge pairs and charged native gate work."""
    if (
        type(seed) is not int
        or seed <= 0
        or not 1536 <= seed.bit_length() <= max_state_bits
        or not 32 <= ticks <= 64
        or sys.platform != "darwin"
        or platform.machine() != "arm64"
        or os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1"
    ):
        return None
    ledger = ResourceLedger(max_nodes, max_cache_entries)
    owner = ledger.register("c0-terminal-cones", "observation-scratch")
    # Decimal conversion, exact width limit, two fixed digit arrays, result.
    nodes = 2 * ((seed.bit_length() + 1) // 2 + 2 * ticks) + 512
    try:
        with ExitStack() as stack:
            try:
                stack.enter_context(ledger.reservation(owner, nodes=nodes, entries=2))
            except BlockContextBudgetExceeded:
                return None
            word = str(seed)
            if (10 ** (len(word) + ticks) - 1).bit_length() > max_state_bits:
                return None
            edges = (*divmod(int(word[:2]), 10), *divmod(int(word[-2:]), 10))
            if edges in CANDIDATE_COMPONENTS[0]:
                return None
            kernel = getattr(reflected_multiply_module(), "c0_terminal_border", None)
            if kernel is None:
                return None
            return cast(Callable[[str, int], TerminalBorder | None], kernel)(
                word, ticks
            )
    finally:
        ledger.mark_disposed(owner)

"""Source-bound whole-run action with exact physical fringe transport."""

from __future__ import annotations

import sys
from decimal import Decimal
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import five_reverse as keys

if TYPE_CHECKING:
    from .source_adapter import FiveReverseSourceAdapter


def _five_digit(digit: int, carry: int) -> int:
    return 5 * digit % 10 + carry


def uniform_band_endpoint(
    adapter: FiveReverseSourceAdapter, source: int, steps: int
) -> int | None:
    """Transport a nonzero uniform interior and its exact physical fringes.

    A central constant run loses at most one digit at each physical tick.
    Every surviving interior digit follows d -> (5*d mod 10) + d//2.
    Both boundary strings carry the exact neighbor into that action. The
    high-end strip applies physical zero normalization at every step.
    """
    source_bits = source.bit_length()
    if source_bits < 2600 or not 1 <= steps <= 63:
        return None
    conversion_limit = sys.get_int_max_str_digits()
    minimum_width = ((source_bits - 1) * 30102) // 100000 + 1
    if (
        (steps < 8 and (conversion_limit == 0 or minimum_width <= conversion_limit))
        or source != adapter.source.seed
        or adapter.ledger.max_nodes is not None
        or adapter.ledger.max_cache_entries is not None
    ):
        return None
    term = adapter.term
    term.check_open()
    adapter.validate_source(adapter.source)
    width_bound = (source_bits * 30103 + 99999) // 100000 + 1
    # The envelope bounds every intermediate row, including the shorter
    # physical width after reversal drops low zeros. Tighter budgets fall back.
    if (3322 * (width_bound + steps + 1) + 999) // 1000 > term.max_state_bits:
        return None
    sample = f"{source % 10**96:096d}"[:24]
    if sample[0] == "0" or sample != sample[0] * len(sample):
        return None

    ledger = adapter.ledger
    nodes = 8 * (width_bound + steps + 2)
    try:
        with ledger.reservation(term._scratch_owner, entries=nodes, nodes=nodes):
            digits = format(Decimal(source), "f")
            middle = len(digits) // 2
            marker = digits[middle]
            if marker == "0":
                return None
            begin = len(digits[:middle].rstrip(marker))
            end = len(digits) - len(digits[middle:].lstrip(marker))
            if begin > 64 or len(digits) - end > 64 or end - begin <= steps + 4:
                return None
            high, low = digits[:begin], digits[end:]
            value = ord(marker) - 48
            count = end - begin
            fringe_reads = 0
            for _ in range(steps):
                prefix = []
                carry = 0
                for symbol in high:
                    digit = ord(symbol) - 48
                    prefix.append(chr(48 + _five_digit(digit, carry)))
                    carry = digit // 2
                inlet = _five_digit(value, carry)
                carry = value // 2
                following = _five_digit(value, carry)
                suffix = []
                for symbol in low:
                    digit = ord(symbol) - 48
                    suffix.append(chr(48 + _five_digit(digit, carry)))
                    carry = digit // 2
                if carry:
                    suffix.append(chr(48 + carry))
                fringe_reads += len(high) + len(low) + 1
                high = "".join(reversed(suffix)).lstrip("0")
                low = chr(48 + inlet) + "".join(reversed(prefix))
                value = following
                count -= 1
            # The receiving endpoint is the only whole output assembled.
            result = int(Decimal(high + chr(48 + value) * count + low))
            term.check_open()
            adapter.validate_source(adapter.source)
            ledger.bump(keys.FIVE_REVERSE_UNIFORM_BAND_ACTIONS)
            ledger.bump(keys.FIVE_REVERSE_UNIFORM_BAND_SYMBOLS, count)
            ledger.bump(keys.FIVE_REVERSE_UNIFORM_FRINGE_READS, fringe_reads)
            ledger.bump(keys.FIVE_REVERSE_UNIFORM_REPRESENTED_TICKS, steps)
            return result
    except BlockContextBudgetExceeded:
        return None

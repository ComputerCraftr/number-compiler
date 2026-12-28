"""Bounded decimal projection from an already issued normalized five-H root."""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger


def issued_five_decimal_band(
    cells: LedgerSLPArena,
    root: int,
    start: int,
    count: int,
    *,
    ledger: ResourceLedger,
    scratch_owner: int,
    max_work: int,
    on_work: Callable[[], None] | None = None,
    on_digit: Callable[[int], bool] | None = None,
) -> tuple[tuple[int, ...], int]:
    """Read units-first physical digits using only demanded base-100 cells.

    The caller must pass the complete normalized H root from the active
    source execution. The outer high carry and the top output cell determine
    the physical width; zero extension applies only outside that width.
    Every source-node visit and emitted digit is charged before use. A visitor
    receives checked digits without an echo tuple; False stops the projection.
    """
    if type(cells) is not LedgerSLPArena or cells.ledger is not ledger:
        raise ValueError("indexed five-H cells belong to another ledger")
    if any(type(value) is not int for value in (root, start, count, max_work)):
        raise TypeError("indexed five-H coordinates and work must be integers")
    if on_digit is not None and not callable(on_digit):
        raise TypeError("indexed five-H digit visitor must be callable")
    if start < 0 or count < 1 or max_work < 0:
        raise ValueError("invalid indexed five-H demand")
    if max_work < count:
        raise BlockContextBudgetExceeded("indexed five-H band exceeds its work budget")
    if not 0 <= root < len(cells.nodes) or cells.nodes[root].length < 1:
        raise ValueError("indexed five-H source root is unavailable")

    work = 0

    def charge() -> None:
        nonlocal work
        if work >= max_work:
            raise BlockContextBudgetExceeded(
                "indexed five-H band exceeds its work budget"
            )
        if on_work is not None:
            on_work()
        work += 1

    def source(index: int) -> int:
        value = symbol_at(cells, root, index, on_visit=charge)
        if not 0 <= value < 100:
            raise ValueError("indexed five-H source cell is not base-100")
        return value

    storage = count if on_digit is None else 0
    with ledger.reservation(scratch_owner, entries=storage, nodes=storage):
        size = cells.nodes[root].length
        high = source(size - 1)
        if high == 0 and size > 1:
            raise ValueError("indexed five-H source is not high-normalized")
        before_high = source(size - 2) if size > 1 else 0
        high_carry = high // 20
        high_cell = (5 * high) % 100 + before_high // 20
        width = 2 * size + (1 if high_carry else -1 if high_cell < 10 else 0)
        digits: list[int] = []
        for position in range(start, start + count):
            charge()
            if position >= width:
                digit = 0
            elif position == 2 * size:
                digit = high_carry
            else:
                index, parity = divmod(position, 2)
                current = source(index)
                before = source(index - 1) if index else 0
                first = 5 * (current % 10) + before // 20
                second = 5 * (current // 10) + first // 10
                if second // 10 != current // 20:
                    raise ArithmeticError("indexed five-H carry seam changed")
                digit = first % 10 if parity == 0 else second % 10
            if on_digit is None:
                digits.append(digit)
            else:
                keep = on_digit(digit)
                if type(keep) is not bool:
                    raise ValueError("indexed five-H visitor returned a non-boolean")
                if not keep:
                    break
        return tuple(digits), work

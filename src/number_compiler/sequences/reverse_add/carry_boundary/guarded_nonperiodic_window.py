"""Conservative finite pair-window projection under issued border growth.

The two exterior carry ports stay arbitrary at every transition. This helper
never constructs an intermediate source occurrence or claims full-root closure.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.slp_walks import iter_symbols
from number_compiler.arithmetic.carry.carry_monoid import apply_carry_fn, value_carry_fn
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import reverse_add as keys

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_border_control import (
        CertifiedBorderGrowth,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


class UnresolvedPairWindow(ValueError):
    """The issued local aperture did not isolate both ordered ports."""


def _members(mask: int, size: int) -> tuple[int, ...]:
    return tuple(index for index in range(size) if mask & (1 << index))


def _singleton(mask: int) -> bool:
    return mask != 0 and mask & (mask - 1) == 0


def _carry_set(symbols: int, inlets: int) -> int:
    result = 0
    for symbol in _members(symbols, 19):
        action = value_carry_fn(symbol, 10)
        for inlet in _members(inlets, 2):
            result |= 1 << apply_carry_fn(action, inlet)
    return result


def _digit_set(symbols: int, inlets: int) -> int:
    result = 0
    for symbol in _members(symbols, 19):
        for inlet in _members(inlets, 2):
            result |= 1 << ((symbol + inlet) % 10)
    return result


def _sum_set(low: int, high: int) -> int:
    result = 0
    for a in _members(low, 10):
        for b in _members(high, 10):
            result |= 1 << (a + b)
    return result


def certified_nonperiodic_ordered_window(
    owner: ReversePairQ19OutputOwner,
    certificate: CertifiedBorderGrowth,
    *,
    start: int,
    count: int,
    halo: int,
    max_cells: int,
    max_work: int,
) -> tuple[tuple[int, int], ...]:
    """Project one finite interior demand, declining any unresolved interface.

    Pair coordinates are measured from the low end. The caller must hold the
    owner's live border certificate; only its issued growth word is used. The
    initial source halo is the sole source acquisition. At each layer both
    exterior incoming carries are widened to {0,1}; shifted high digits at
    every birth and both requested cut inlets must be singletons.
    """
    from number_compiler.sequences.reverse_add.admission.q19_border_control import (
        CertifiedBorderGrowth,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )

    if (
        type(owner) is not ReversePairQ19OutputOwner
        or type(certificate) is not CertifiedBorderGrowth
    ):
        raise TypeError("nonperiodic projection requires a live border certificate")
    certificate.validate(owner, certificate.source)
    if any(type(x) is not int for x in (start, count, halo, max_cells, max_work)):
        raise TypeError("nonperiodic projection bounds must be exact integers")
    steps = len(certificate.growth_word)
    if not 1 <= steps <= 128 or start < 0 or count < 1 or halo < steps + 1:
        raise ValueError("invalid nonperiodic projection geometry")
    if max_cells < 1 or max_work < 1:
        raise ValueError("nonperiodic projection caps must be positive")
    low, high = start - halo, start + count + halo
    if low < 0 or high > certificate.source.pair_width // 2:
        raise UnresolvedPairWindow("source aperture reaches an exterior or center seam")
    span = high - low
    if span > max_cells:
        raise BlockContextBudgetExceeded("nonperiodic projection exceeds cell budget")
    # Bound every per-cell symbol/inlet Cartesian product before source reads.
    source_work = 4 * (span + 1) * (len(owner.arena.nodes) + 1)
    work = source_work + 4096 * sum(span - 2 * step for step in range(steps))
    if work > max_work:
        raise BlockContextBudgetExceeded("nonperiodic projection exceeds work budget")
    with owner.ledger.reservation(
        owner.scratch_owner, nodes=8 * span, entries=8 * span
    ):

        def source_visit(_is_node: bool) -> None:
            owner.ledger.bump(keys.REVERSE_Q19_POINT_REGION_VISITS)

        # Below the center, Q19's source half-field is stored from pair zero
        # after its parity tag. The shared walker charges its live stack and
        # reports every traversal visit; no repeated point descent is needed.
        source_symbols = tuple(
            iter_symbols(
                owner.arena,
                certificate.source.root,
                begin=low + 1,
                end=high + 1,
                ledger=owner.ledger,
                owner=owner.scratch_owner,
                on_task=source_visit,
            )
        )
        if len(source_symbols) != span or any(
            type(s) is not int or not 0 <= s <= 18 for s in source_symbols
        ):
            raise ValueError("nonperiodic projection source extent or alphabet changed")
        cells = [1 << symbol for symbol in source_symbols]
        ordered: list[tuple[int, int]] = []
        for layer, growth in enumerate(certificate.growth_word):
            n = len(cells)
            left, right = [0] * n, [0] * n
            carry = 3
            for i, symbols in enumerate(cells):
                left[i] = carry
                carry = _carry_set(symbols, carry)
            carry = 3
            for i in range(n - 1, -1, -1):
                right[i] = carry
                carry = _carry_set(cells[i], carry)
            begin, end = start - low, start + count - low
            if not _singleton(left[begin]) or not _singleton(right[end - 1]):
                raise UnresolvedPairWindow("ordered cut carry remains non-singleton")
            output: list[int] = []
            for i in range(1, n - 1):
                low_digits = _digit_set(cells[i], left[i])
                if growth:
                    shifted_inlet = _carry_set(cells[i], right[i])
                    high_digits = _digit_set(cells[i - 1], shifted_inlet)
                    if begin <= i < end and not _singleton(high_digits):
                        raise UnresolvedPairWindow(
                            "birth high predecessor remains non-singleton"
                        )
                else:
                    high_digits = _digit_set(cells[i], right[i])
                if layer == steps - 1 and begin <= i < end:
                    if not _singleton(low_digits) or not _singleton(high_digits):
                        raise UnresolvedPairWindow(
                            "ordered output remains non-singleton"
                        )
                    ordered.append(
                        (low_digits.bit_length() - 1, high_digits.bit_length() - 1)
                    )
                output.append(_sum_set(low_digits, high_digits))
            cells = output
            low += 1
        selected = cells[start - low : start - low + count]
        if len(selected) != count or any(not _singleton(mask) for mask in selected):
            raise UnresolvedPairWindow("demanded pair output remains non-singleton")
        if len(ordered) != count:
            raise ValueError("nonperiodic ordered output extent changed")
        certificate.validate(owner, certificate.source)
        return tuple(ordered)


def certified_nonperiodic_pair_window(
    owner: ReversePairQ19OutputOwner,
    certificate: CertifiedBorderGrowth,
    *,
    start: int,
    count: int,
    halo: int,
    max_cells: int,
    max_work: int,
) -> tuple[int, ...]:
    """Project source-bound pair sums through the same ordered response."""
    ordered = certified_nonperiodic_ordered_window(
        owner,
        certificate,
        start=start,
        count=count,
        halo=halo,
        max_cells=max_cells,
        max_work=max_work,
    )
    return tuple(low + high for low, high in ordered)

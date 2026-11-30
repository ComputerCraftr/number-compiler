"""Correction-only 5rev10 readouts over exact normalized source apertures."""

from __future__ import annotations

from collections.abc import Callable

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.dyadic_readout import DyadicReadout
from number_compiler.arithmetic.fields.radix import digits_lsd, value_from_lsd_digits

from .quotients import (
    MAX_MOVING_CUT_DIGIT_ACTIONS,
    MovingCutBudgetExceeded,
    physical_low_band_from_h,
)


def _correction_suffix(
    read: Callable[[int, int], int],
    generation: int,
    bits: int,
    *,
    max_places: int,
    max_pairs: int,
) -> tuple[int, int, int] | None:
    """Return the residue, correction count and peak live numerator precision."""
    demanded = bits
    actions: list[tuple[int, DyadicReadout, int, int, int]] = []
    peak = 0
    for tick in range(generation - 2, -1, -2):
        if len(actions) == max_pairs:
            return None
        places = min(demanded, max_places)
        suffix = read(tick, places)
        while not suffix and places < max_places:
            places = min(2 * places, max_places)
            suffix = read(tick, places)
        if not suffix:
            # The normalized source tail is unobserved through this aperture.
            # Zero is handled by the orbit owner before entering this loop.
            return None

        tail = suffix
        trailing = 0
        while tail % 10 == 0:
            tail //= 10
            trailing += 1
        # For nonzero x the first reverse discards trailing zeros. The
        # remaining least digit doubles as the leading digit of reverse(x).
        # Multiplication by five widens precisely when this digit is >= 2.
        shift = 1 + trailing - int(tail % 10 >= 2)
        action = DyadicReadout(250, shift, 5**shift)
        numerator = action.numerator_bits(demanded)
        if numerator > max_places:
            return None
        actions.append((tick, action, demanded, suffix, places))
        peak = max(peak, numerator)
        demanded = action.input_bits(demanded)
        if not demanded:
            break
    if demanded:
        return None

    value, known = 0, 0
    for tick, action, output, suffix, places in reversed(actions):
        numerator = action.numerator_bits(output)
        if numerator > places:
            suffix = read(tick, numerator)
        mask = value_from_lsd_digits(
            (digit // 2 for digit in digits_lsd(suffix % 10**numerator, 10)), 10
        )
        value = action.apply(
            value,
            -495 * mask,
            output_bits=output,
            input_bits=known,
            correction_bits=numerator,
        )
        known = output
    return value, len(actions), peak


def five_reverse_dyadic_residue(
    seed: int, generation: int, bits: int, *, max_steps: int, max_state_bits: int
) -> tuple[int, int, int] | None:
    """Try a bounded correction-only readout from the exact reflected H source."""
    seed = require_integer(seed, "five-reverse source", 0)
    generation = require_integer(generation, "five-reverse residue generation", 0)
    bits = require_integer(bits, "five-reverse residue precision", 1)
    if generation > max_steps or seed.bit_length() > max_state_bits:
        return None
    if seed == 0 or generation == 0:
        return seed % (1 << bits), 0, 0
    max_places = min(128, max_state_bits // 4)
    if (
        bits > max_places
        or len(digits_lsd(seed, 10)) + generation > max_state_bits // 4
    ):
        return None

    work_remaining = MAX_MOVING_CUT_DIGIT_ACTIONS

    def charge(actions: int) -> None:
        nonlocal work_remaining
        if actions > work_remaining:
            raise MovingCutBudgetExceeded(
                "correction suffix exceeds the moving-cut budget"
            )
        work_remaining -= actions

    def read(tick: int, places: int) -> int:
        return physical_low_band_from_h(
            seed, tick, places, max_places=max_places, charge_actions=charge
        )

    try:
        return _correction_suffix(
            read, generation, bits, max_places=max_places, max_pairs=max_steps // 2
        )
    except MovingCutBudgetExceeded:
        return None

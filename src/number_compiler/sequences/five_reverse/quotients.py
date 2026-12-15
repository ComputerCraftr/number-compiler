"""Source-free 5rev10 digit-field and renormalized-H projections.

The mod-225 digit field is a universal autonomous quotient. The H action is
an unnormalized auxiliary quotient at fixed precision. Normalized physical
low bands require the separate, explicitly bounded moving cut below.
"""

from __future__ import annotations

import os
from collections.abc import Callable
from dataclasses import dataclass

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.periodic_slp import periodic_word
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import digits_lsd, reverse_radix_integer
from number_compiler.resources.lifecycle import cleanup_on_error

MAX_MOVING_CUT_DIGIT_ACTIONS = 500_000


class MovingCutBudgetExceeded(ValueError):
    """The exact physical band needs more modular digit work than admitted."""


@dataclass(frozen=True, slots=True)
class DigitField225State:
    """The universal concatenated ``decimal(5*d)`` field modulo 225."""

    residue: int

    def __post_init__(self) -> None:
        require_integer(self.residue, "mod-225 digit-field residue", 0, 224)

    def successor(self) -> DigitField225State:
        return DigitField225State((5 * self.residue) % 225)

    def power(self, generations: int) -> DigitField225State:
        generations = require_integer(generations, "digit-field generation", 0)
        return DigitField225State((pow(5, generations, 225) * self.residue) % 225)

    def next_mod1125(self, *, leading_source_digit: int) -> int:
        """Lift one successor using an independently issued leading digit."""
        digit = require_integer(leading_source_digit, "leading source digit", 0, 9)
        low = 25 if digit % 2 else 25 * digit % 125
        return self.successor().lift_mod1125(low)

    def lift_mod1125(self, low_field: int) -> int:
        """Combine this field with a caller-authenticated residue modulo 125."""
        low = require_integer(low_field, "field residue modulo 125", 0, 124)
        if self.residue % 25 != low % 25:
            raise ValueError("digit-field residues disagree modulo 25")
        return self.residue + 225 * ((self.residue // 25 - low // 25) % 5)


def _digit_field225_initial(seed: int) -> int:
    tail = 5 * (seed % 10) % 25
    return tail + 25 * (4 * (5 * (seed % 9) - tail) % 9)


def digit_field225(seed: int, generation: int) -> DigitField225State:
    """Return the exact all-source mod-225 field without building terms."""
    seed = require_integer(seed, "five-reversal seed", 0)
    generation = require_integer(generation, "digit-field generation", 0)
    return DigitField225State(_digit_field225_initial(seed)).power(generation)


def digit_field225_signal_word(
    arena: LedgerSLPArena,
    scratch_owner: int,
    state: DigitField225State,
    samples: int,
) -> int:
    """Publish the settled mod-225 field's six-phase quotient signal.

    Symbols are ``residue // 25``, not physical digits. The caller owns the
    source binding and physical clock associated with this field state.
    """
    if type(state) is not DigitField225State:
        raise TypeError("digit-field signal needs its exact quotient state")
    state.__post_init__()
    if state.residue % 25:
        raise ValueError("digit field has not entered its multiple-of-25 band")
    samples = require_integer(samples, "digit-field samples", 0)
    if samples.bit_length() > 4096:
        raise ValueError("digit-field sample count exceeds its work budget")
    checkpoint = len(arena.nodes)
    with (
        cleanup_on_error(lambda: arena.rollback_unpublished_suffix(checkpoint)),
        arena.ledger.reservation(scratch_owner, nodes=6),
    ):
        current = state
        period: list[int] = []
        for _ in range(6):
            period.append(current.residue // 25)
            current = current.successor()
        if current != state:
            raise AssertionError("digit-field six-phase return failed")
        return periodic_word(arena, period, samples)


def _h_step_mod(value: int, modulus: int) -> int:
    """Apply H=E∘(5*) using only the requested low decimal digits."""
    source = (5 * value) % modulus
    previous_parity = 0
    result = 0
    place = 1
    while source:
        source, digit = divmod(source, 10)
        half, parity = divmod(digit, 2)
        result += (half + 5 * previous_parity) * place
        previous_parity = parity
        place *= 10
    if place < modulus:
        result += 5 * previous_parity * place
    return result


def _h_packed_power(source: int, exponent: int, places: int) -> int:
    """Portable radix action using the same two alternating carry maps.

    The precision is fixed. One packed Word-RAM operation per layer replaces
    scalar decimal-lane iteration; the temporal loop itself remains bounded.
    """
    from .packed_two_step import (
        _conjugated_five,
        _lane_masks,
        _multiply_five,
        decimal_to_packed,
        packed_to_decimal,
    )

    mask = (1 << (4 * places)) - 1
    ones, evens = _lane_masks(places)
    word = decimal_to_packed(source % 10**places)
    for _ in range(exponent):
        word = (
            _conjugated_five(_multiply_five(word, ones, evens) & mask, ones, evens)
            & mask
        )
        if not word:
            return 0
    return packed_to_decimal(word)


def h_power_mod(source: int, exponent: int, places: int) -> int:
    """Compute H^exponent(source) mod 10^places in the finite quotient.

    Small fixed-precision reads use the packed portable radix action.
    Budget-constrained moving-cut reads can instead use the bounded native
    inverse carry-face contraction below.
    """
    source = require_integer(source, "H source", 0)
    exponent = require_integer(exponent, "H exponent", 0)
    places = require_integer(places, "H decimal places", 1, 4096)
    if exponent >= 2 * places or not source:
        return 0
    return _h_packed_power(source, exponent, places)


def _native_h_aperture(
    source: int,
    exponent: int,
    places: int,
    budget: int,
    charge: Callable[[int], None],
) -> int:
    """Contract a raw H aperture, checking both work and represented cells.

    Charge compiler work plus the larger of explicit action work and
    represented radix crossings, conservatively counting both elementary
    radix layers. A refusal is not followed by another acquisition.
    """
    from number_compiler.arithmetic.automata.mixed_radix_carry import (
        CARRY_FACTOR_WORK_LIMIT,
        compile_carry_support,
    )
    from number_compiler.kernels import reflected_multiply_module

    call = getattr(reflected_multiply_module(), "raw_radix_faces", None)
    if (
        not callable(call)
        or os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1"
        or budget < CARRY_FACTOR_WORK_LIMIT
        or exponent >= 2 * places
    ):
        raise MovingCutBudgetExceeded("moving-cut digit actions exceed their budget")
    support = compile_carry_support(CARRY_FACTOR_WORK_LIMIT, inverse=True)
    charge(support.work)
    allowance = budget - support.work
    seed = bytes(digits_lsd(source % 10**places, 10))
    current, prior, units, previous, refused, stats = call(
        seed,
        support.table,
        5,
        2 * exponent,
        0,
        places,
        0,
        -1,
        0,
        0,
        0,
        allowance,
    )
    work, _tiles, _fringe, represented, _visits, _live = stats
    cost = max(work, represented)
    if cost > allowance:
        raise ArithmeticError("native H exceeded its checked work limit")
    charge(cost)
    if refused:
        raise MovingCutBudgetExceeded("native H carry action exceeds its budget")
    if (
        len(current) != places
        or prior
        or not 0 <= units <= 9
        or current[0] != units
        or max(current) > 9
        or previous != -1
    ):
        raise ArithmeticError("invalid ordered native H aperture")
    result = 0
    for digit in reversed(current):
        result = 10 * result + digit
    return result


@dataclass(frozen=True, slots=True)
class ReflectedHSource:
    """An exact auxiliary H source before final decimal normalization."""

    source: int
    exponent: int


def reflected_h_source(seed: int, generation: int) -> ReflectedHSource:
    """Resolve the odd/even source of the all-future symbolic expression."""
    require_integer(seed, "five-reversal seed", 0)
    require_integer(generation, "physical generation", 1)
    if generation % 2:
        return ReflectedHSource(reverse_radix_integer(seed, 10), generation // 2)
    parity_mask = 0
    for digit in reversed(digits_lsd(seed, 10)):
        parity_mask = 10 * parity_mask + digit % 2
    return ReflectedHSource((seed + 99 * parity_mask) // 2, generation // 2 - 1)


def digit_field_residue(
    physical_suffix: int,
    source_mod9: int,
    places: int,
) -> int:
    """Recover the variable-width field at 9*5^places from its physical suffix."""
    require_integer(places, "base-five digit-field places", 3, 128)
    require_integer(
        physical_suffix, "decimal digit-field suffix", 0, 10 ** (places - 1) - 1
    )
    require_integer(source_mod9, "physical residue mod 9", 0, 8)
    modulus: int = 5**places
    tail = 0
    for digit in reversed(digits_lsd(physical_suffix, 10)):
        code = 5 * digit
        tail = (tail * (10 if code < 10 else 100) + code) % modulus
    return tail + modulus * ((5 * source_mod9 - tail) * pow(modulus, -1, 9) % 9)


def physical_low_band_from_h(
    seed: int,
    generation: int,
    digits: int,
    *,
    max_places: int = 4096,
    max_digit_actions: int = MAX_MOVING_CUT_DIGIT_ACTIONS,
    charge_actions: Callable[[int], None] | None = None,
) -> int:
    """Return an exact normalized physical low band by the bounded moving cut."""
    seed = require_integer(seed, "five-reversal seed", 0)
    generation = require_integer(generation, "physical generation", 0)
    digits = require_integer(digits, "physical band digits", 1, 128)
    max_places = require_integer(max_places, "maximum H places", 1, 4096)
    max_digit_actions = require_integer(max_digit_actions, "H digit-action budget", 1)
    if digits > max_places:
        raise MovingCutBudgetExceeded("physical band exceeds the precision budget")
    band_modulus: int = 10**digits
    if generation == 0 or seed == 0:
        return seed % band_modulus
    source = reflected_h_source(seed, generation)

    def charge(actions: int) -> None:
        nonlocal max_digit_actions
        if actions > max_digit_actions:
            raise MovingCutBudgetExceeded(
                "moving-cut digit actions exceed their budget"
            )
        max_digit_actions -= actions
        if charge_actions is not None:
            charge_actions(actions)

    prefer_native = False

    def evaluate(places: int) -> int:
        actions = source.exponent * places if source.exponent < 2 * places else 0
        if prefer_native or actions > max_digit_actions:
            return _native_h_aperture(
                source.source, source.exponent, places, max_digit_actions, charge
            )
        charge(actions)
        return h_power_mod(source.source, source.exponent, places)

    places = min(digits, max_places)
    # A compact H source with a long nilpotent prefix can consume the entire
    # budget opening intermediate apertures. If the wide conservative probe
    # cannot fit, try one exact zero-clipped source contraction instead.
    candidate = min(max_places, max(digits, source.exponent + digits))
    if (
        source.exponent >= 512
        and source.source.bit_length() <= 64
        and source.exponent < 2 * candidate
        and source.exponent * min(max_places, 1 << source.exponent.bit_length())
        > max_digit_actions
        and max_digit_actions >= 60_000
    ):
        from number_compiler.kernels import reflected_multiply_module

        if os.environ.get(
            "NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1"
        ) == "1" and callable(
            getattr(reflected_multiply_module(), "raw_radix_faces", None)
        ):
            places = candidate
            prefer_native = True
    while True:
        residue = evaluate(places)
        if residue:
            selected = residue
            valuation = 0
            while residue % 10 == 0:
                residue //= 10
                valuation += 1
            needed_places = valuation + digits
            if needed_places > max_places:
                raise MovingCutBudgetExceeded("moving-cut precision exceeds its budget")
            lifted = selected if needed_places <= places else evaluate(needed_places)
            cut: int = 10**valuation
            return (5 * (lifted // cut)) % band_modulus
        if places == max_places:
            raise MovingCutBudgetExceeded(
                "moving-cut valuation exceeds its precision budget"
            )
        places = min(max_places, places * 2)

"""Source-checked contracting returns for repeating binary rationals.

The finite search establishes a residue/width-phase cycle and checks its
entire affine guard interval. A declined search grants no return authority.
"""

from dataclasses import dataclass
from fractions import Fraction

from number_compiler.arithmetic.automata.affine_port_action import AffinePortAction
from number_compiler.arithmetic.fields.bit_reversal import reverse_dense_bits


def _period_bound(denominator: int, limit: int) -> int | None:
    remainder = 1
    for width in range(1, limit + 1):
        remainder = (2 * remainder) % denominator
        if remainder == 1:
            return width
    return None


@dataclass(frozen=True, slots=True)
class _ReturnPlan:
    denominator: int
    length: int
    entry_value: int
    entry_width: int
    forcing: int
    births: int
    repeats: int
    tail: int
    cycle: tuple[tuple[int, int, int], ...]


def _contracting_binary_plan(
    source: Fraction, ticks: int, max_bits: int, discovery_limit: int
) -> _ReturnPlan | None:
    """Check the actual ordered cycle and its full guarded contraction cone."""
    if (
        type(source) is not Fraction
        or source <= 0
        or type(ticks) is not int
        or ticks < 128
        or type(max_bits) is not int
        or max_bits < 1
        or type(discovery_limit) is not int
        or discovery_limit < 1
        or source.denominator % 2 == 0
        or source.denominator == 1
        or source.denominator.bit_length() > 32
        or source.numerator.bit_length() > max_bits
    ):
        return None
    length = _period_bound(source.denominator, min(32, max_bits - 1))
    if length is None:
        return None
    denominator = (1 << length) - 1
    if denominator % source.denominator:
        return None
    factor = denominator // source.denominator
    if source.numerator.bit_length() + factor.bit_length() - 1 > max_bits:
        return None
    value = source.numerator * factor
    if value.bit_length() > max_bits:
        return None
    initial_value = value
    initial_width = (value // denominator).bit_length()
    states: list[tuple[int, int, int]] = []
    seen: dict[tuple[int, int], int] = {}
    for step in range(min(ticks, discovery_limit, 4096)):
        whole, residue = divmod(value, denominator)
        if residue == 0:
            return None
        width = whole.bit_length()
        key = residue, width % length
        if width and key in seen:
            entry = seen[key]
            break
        if width:
            seen[key] = step
        reversed_residue = reverse_dense_bits(residue, length)
        if reversed_residue.bit_length() + width > max_bits:
            return None
        following = value + (reversed_residue << width)
        if following.bit_length() > max_bits:
            return None
        birth = (following // denominator).bit_length() - width
        if birth not in (0, 1):
            return None
        states.append((residue, reversed_residue, birth))
        value = following
    else:
        return None
    cycle = states[entry:]
    period = len(cycle)
    remaining = ticks - entry
    repeats, tail = divmod(remaining, period)
    if repeats < 2:
        return None
    births = 0
    forcing = 0
    for _, reversed_residue, birth in cycle:
        forcing += reversed_residue << births
        births += birth
    if births == 0 or births % length or births + length > max_bits:
        return None
    entry_births = 0
    entry_forcing = 0
    for _, reversed_residue, birth in states[:entry]:
        entry_forcing += reversed_residue << entry_births
        entry_births += birth
    entry_width = initial_width + entry_births
    entry_value = initial_value + (entry_forcing << initial_width)
    fixed = Fraction(forcing, denominator * ((1 << births) - 1))
    current_fixed = fixed
    current_actual = Fraction(entry_value, denominator << entry_width)
    for _, reversed_residue, birth in cycle:
        actual_next = current_actual + Fraction(reversed_residue, denominator)
        fixed_next = current_fixed + Fraction(reversed_residue, denominator)
        if birth == 0:
            if not (actual_next < 1 and fixed_next <= 1):
                return None
        elif not (1 <= actual_next < 2 and 1 <= fixed_next < 2):
            return None
        current_fixed = fixed_next / (1 << birth)
        current_actual = actual_next / (1 << birth)
    if current_fixed != fixed:
        return None
    growth = repeats * births
    tail_births = sum(birth for _, _, birth in cycle[:tail])
    # Account for the entire integer numerator before constructing the power.
    if (
        entry_width + growth + tail_births + length + forcing.bit_length() + 1
        > max_bits
    ):
        return None
    return _ReturnPlan(
        denominator,
        length,
        entry_value,
        entry_width,
        forcing,
        births,
        repeats,
        tail,
        tuple(cycle),
    )


def contracting_binary_endpoint(
    source: Fraction, ticks: int, max_bits: int, *, discovery_limit: int = 4096
) -> Fraction | None:
    """Produce a bounded exact endpoint only after checking its return cone."""
    plan = _contracting_binary_plan(source, ticks, max_bits, discovery_limit)
    if plan is None:
        return None
    denominator = plan.denominator
    entry_value = plan.entry_value
    entry_width = plan.entry_width
    forcing = plan.forcing
    births = plan.births
    repeats = plan.repeats
    tail = plan.tail
    cycle = plan.cycle
    geometric = AffinePortAction(None, 1 << births, 1).power(repeats).carry
    value = entry_value + (forcing << entry_width) * geometric
    for expected_residue, reversed_residue, _ in cycle[:tail]:
        whole, residue = divmod(value, denominator)
        if residue == 0 or residue != expected_residue:
            return None
        shift = whole.bit_length()
        if reversed_residue.bit_length() + shift > max_bits:
            return None
        value += reversed_residue << shift
        if value.bit_length() > max_bits:
            return None
    result = Fraction(value, denominator)
    if max(result.numerator.bit_length(), result.denominator.bit_length()) > max_bits:
        return None
    return result


def contracting_binary_fraction(
    source: Fraction,
    ticks: int,
    max_bits: int,
    *,
    discovery_limit: int = 4096,
) -> Fraction | None:
    """Issue only the fractional coordinate without constructing the whole part."""
    plan = _contracting_binary_plan(source, ticks, max_bits, discovery_limit)
    if plan is None:
        return None
    modulus = plan.denominator
    action = AffinePortAction.reduced(modulus, pow(2, plan.births, modulus), 1)
    geometric = action.power(plan.repeats).carry
    residue = (
        plan.entry_value + plan.forcing * pow(2, plan.entry_width, modulus) * geometric
    ) % modulus
    phase = (plan.entry_width + plan.repeats * plan.births) % plan.length
    for expected, reflected, birth in plan.cycle[: plan.tail]:
        if residue != expected:
            raise ArithmeticError("binary return lost its ordered residue phase")
        residue = (residue + pow(2, phase, modulus) * reflected) % modulus
        phase = (phase + birth) % plan.length
    if residue != plan.cycle[plan.tail][0]:
        raise ArithmeticError("binary return lost its terminal residue")
    return Fraction(residue, modulus)

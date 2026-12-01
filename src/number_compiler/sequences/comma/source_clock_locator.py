"""Factored one-based source clock for the first authenticated cycle wrap.

Callers must obtain every callback from the same live indexed source-cycle lease.
No action record or chart passed to this module grants release authority.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from fractions import Fraction

from number_compiler.sequences.comma.arithmetic import sector_child_increments
from number_compiler.sequences.comma.boundary_quotient import AffineWeight
from number_compiler.sequences.comma.source_cycle_candidate import (
    SourceCycleCandidate,
    SourceCycleRow,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    DescriptorStep,
    Position,
    Recipe,
    SectorKey,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    NearSector,
    Sector,
)

Charge = Callable[[int], None]


def _clock_sector(
    sector: Sector, exponent: int, charge_work: Charge, charge_bits: Charge
) -> tuple[Fraction, Fraction]:
    """Separate one complete sector's source-scale and constant clock terms."""
    charge_work(1)
    if type(sector) not in (EntrySector, NearSector):
        raise ValueError("source-clock has a foreign sector")
    if sector.delta != 0:
        raise ValueError("source-clock sector uses an unsupported exponent shift")
    if type(sector) is NearSector:
        return Fraction(0), Fraction(sector.germ_duration)
    if type(sector) is not EntrySector or sector.phase != exponent % 924:
        raise ValueError("source-clock Entry does not match the exponent")
    multiplier, remainder = divmod(sector.period, sector.cycle_length)
    if remainder:
        raise ValueError("source-clock Entry has a fractional physical multiplier")
    places = exponent + sector.delta
    edge = sector.offset + sector.headroom
    charge_bits(
        edge.bit_length() + sector.period.bit_length() * (1 + places.bit_length())
    )
    if edge.bit_length() > 3 * places and edge > 10**places:
        raise ValueError("source-clock Entry begins outside its decimal sector")
    remainder = (pow(10, places, sector.period) - edge) % sector.period
    # (10**places - edge - remainder) / multiplier is the exact
    # number of Entry physical ticks, followed by its bounded germ.
    return (
        Fraction(10**sector.delta, multiplier),
        Fraction(sector.germ_duration * multiplier - edge - remainder, multiplier),
    )


def fold_round_clock(
    steps: tuple[DescriptorStep, ...],
    programs: Mapping[SectorKey, Sector],
    exponent: int,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> tuple[Fraction, Fraction, Sector]:
    """Fold an authenticated complete round without forming its decimal scale."""
    if (
        type(steps) is not tuple
        or not steps
        or len(steps) > 4096
        or type(exponent) is not int
        or exponent < 5
        or not callable(charge_work)
        or not callable(charge_bits)
    ):
        raise ValueError("invalid source-clock round")
    coefficient = Fraction(0)
    constant = Fraction(0)
    terminal: Sector | None = None
    for index, step in enumerate(steps):
        if type(step) is not DescriptorStep:
            raise ValueError("source-clock has a foreign descriptor node")
        last = index == len(steps) - 1
        if (last and step.action not in ("Stop", "Cross")) or (
            not last and step.action != "Next"
        ):
            raise ValueError("source-clock descriptor order changed")
        if (step.action == "Stop") != (step.successor is None):
            raise ValueError("source-clock descriptor successor changed")
        if not last and step.successor != steps[index + 1].source:
            raise ValueError("source-clock descriptor join changed")
        sector = programs.get((exponent % 924, step.source))
        if type(sector) is EntrySector:
            expected: Position = ("Entry", sector.leading, sector.delta, sector.offset)
        elif type(sector) is NearSector:
            expected = ("Near", sector.leading, sector.delta, sector.headroom)
        else:
            raise ValueError("source-clock descriptor has no sector")
        if expected != step.source:
            raise ValueError("source-clock sector differs from its chart")
        scale, constant_part = _clock_sector(sector, exponent, charge_work, charge_bits)
        charge_bits(
            coefficient.numerator.bit_length()
            + coefficient.denominator.bit_length()
            + constant.numerator.bit_length()
            + constant.denominator.bit_length()
            + scale.numerator.bit_length()
            + scale.denominator.bit_length()
            + constant_part.numerator.bit_length()
            + constant_part.denominator.bit_length()
        )
        coefficient += scale
        constant += constant_part + (step.action != "Stop")
        terminal = sector
    assert terminal is not None
    return coefficient, constant, terminal


def _check_fork(
    terminal: Sector, exponent: int, row: SourceCycleRow, charge_work: Charge
) -> None:
    """Check the selected physical fork from its bounded terminal collar."""
    charge_work(1)
    leading = terminal.leading
    correction = -terminal.headroom + terminal.germ_displacement[-1]
    if correction >= 0 or (-correction).bit_length() > 3 * (exponent + terminal.delta):
        raise ValueError("source-clock terminal has no bounded negative collar")
    options = sector_child_increments(leading, correction % 10, -correction)
    if len(options) != 2:
        raise ValueError("source-clock terminal is not an ordered fork")
    selected = 0 if row.selected == "N" else 1
    if leading + 1 != row.fork or correction + options[selected] != (
        -1 if selected == 0 else 0
    ):
        raise ValueError("source-clock fork selection differs from its chart")


def source_clock_at_entry(
    *,
    prefix_cut: Callable[[int], int],
    prelude: Callable[[int, Position], Recipe],
    cycle: Callable[[], SourceCycleCandidate],
    rounds_for: Callable[[SourceCycleRow, Position], Iterable[Recipe]],
    charge_work: Charge,
    charge_bits: Charge,
) -> tuple[AffineWeight, int, EntrySector]:
    """Issue the source-index formula at the first wrap's 1/0/3 Entry.

    The one-based source index is (weight.numerator_scale * 10**exponent +
    weight.numerator_offset) / weight.denominator. No index or term is
    expanded. The sector is the actual record loaded by the indexed lease.
    """
    if not all(
        callable(f)
        for f in (prefix_cut, prelude, cycle, rounds_for, charge_work, charge_bits)
    ):
        raise TypeError("source-clock issuer needs source-bound callbacks")
    if prefix_cut(1939) != 100003:
        raise ValueError("source-clock prefix does not start at the checked Entry")
    source: Position = ("Entry", 1, 0, 3)
    exponent = 5
    coefficient, constant = Fraction(0), Fraction(1940)
    prelude_offsets = (3, 68, 79, 90, 27, 47)
    prelude_durations = (17204, 179836, 1782971, 17371823, 176242784, 217391301)
    for number, offset in enumerate(prelude_offsets):
        if source != ("Entry", 1, 0, offset):
            raise ValueError("source-clock prelude source changed")
        steps, programs = prelude(number, source)
        if not steps or steps[0].source != source:
            raise ValueError("source-clock prelude recipe has the wrong source")
        scale, extra, terminal = fold_round_clock(
            steps, programs, exponent, charge_work=charge_work, charge_bits=charge_bits
        )
        if scale * 10**exponent + extra != prelude_durations[number]:
            raise ValueError("source-clock prelude duration changed")
        charge_bits(
            coefficient.numerator.bit_length()
            + coefficient.denominator.bit_length()
            + constant.numerator.bit_length()
            + constant.denominator.bit_length()
        )
        coefficient += scale
        constant += extra
        if number < 5:
            successor = steps[-1].successor
            if (
                steps[-1].action != "Cross"
                or successor is None
                or successor[:3] != ("Entry", 1, 1)
            ):
                raise ValueError("source-clock prelude crossing changed")
            source = ("Entry", 1, 0, successor[3])
            exponent += 1
            coefficient /= 10
        else:
            if steps[-1].action != "Stop":
                raise ValueError("source-clock first stop changed")
            row = SourceCycleRow("N", 2, 10, 0, 2, "N")
            _check_fork(terminal, exponent, row, charge_work)
            constant += 1
            source = ("Near", 1, 0, 1)
    source_cycle = cycle()
    if type(source_cycle) is not SourceCycleCandidate or len(source_cycle.rows) != 314:
        raise ValueError("source-clock requires the admitted complete cycle")
    for row in source_cycle.rows:
        if type(row) is not SourceCycleRow or row.phase != exponent % 924:
            raise ValueError("source-clock cycle phase changed")
        expected_source: Position = (
            ("Near", row.digit - 1, 0, 1)
            if row.kind == "N"
            else ("Entry", row.digit, 0, 0)
        )
        if source != expected_source:
            raise ValueError("source-clock ordered cycle source changed")
        last_number = -1
        for number, (steps, programs) in enumerate(rounds_for(row, expected_source)):
            last_number = number
            if number > row.crossings:
                raise ValueError("source-clock supplied too many rounds")
            if not steps or steps[0].source != source:
                raise ValueError("source-clock round source changed")
            crossing = number < row.crossings
            if steps[-1].action != ("Cross" if crossing else "Stop"):
                raise ValueError("source-clock round termination changed")
            if exponent == 929 and source == ("Entry", 1, 0, 3):
                sector = programs.get((exponent % 924, source))
                if type(sector) is not EntrySector:
                    raise ValueError("source-clock target Entry is unavailable")
                numerator = coefficient.numerator * constant.denominator
                offset = constant.numerator * coefficient.denominator
                denominator = coefficient.denominator * constant.denominator
                charge_bits(
                    numerator.bit_length()
                    + abs(offset).bit_length()
                    + denominator.bit_length()
                )
                return AffineWeight(numerator, offset, denominator), exponent, sector
            scale, extra, terminal = fold_round_clock(
                steps,
                programs,
                exponent,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            charge_bits(
                coefficient.numerator.bit_length()
                + coefficient.denominator.bit_length()
                + constant.numerator.bit_length()
                + constant.denominator.bit_length()
            )
            coefficient += scale
            constant += extra
            if crossing:
                successor = steps[-1].successor
                if successor is None or successor[:3] != ("Entry", 1, 1):
                    raise ValueError("source-clock crossing changed")
                source = ("Entry", 1, 0, successor[3])
                exponent += 1
                coefficient /= 10
            else:
                _check_fork(terminal, exponent, row, charge_work)
                constant += 1
                source = (
                    ("Near", row.fork - 1, 0, 1)
                    if row.selected == "N"
                    else ("Entry", row.fork, 0, 0)
                )
        if last_number != row.crossings:
            raise ValueError("source-clock supplied too few rounds")
    raise ValueError("source-clock did not reach the first wrapped Entry")

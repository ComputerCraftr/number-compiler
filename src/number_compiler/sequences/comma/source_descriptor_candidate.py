"""Untrusted structural interpreter for source-sector descriptor programs.

Neither literal records nor descriptor shape grant an admission. Native export,
complete program coverage, and the runtime correspondence remain separate.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from hashlib import sha256
from itertools import pairwise
from types import MappingProxyType
from typing import TYPE_CHECKING, Final, Literal, cast

from number_compiler.arithmetic.contracts.input_validation import is_object_list
from number_compiler.sequences.comma.artifact_json import (
    canonical_json_bytes,
    decode_future_candidate_json,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    DecimalSourceCut,
    EntrySector,
    NearSector,
    PhysicalFragment,
    Sector,
    SignedSourceCut,
    sector_decimal_cut,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.source_cycle_candidate import (
        SourceCycleCandidate,
        SourceCycleRow,
    )

COMPACT_RECIPE_SCHEMA: Final[str] = "comma-round-recipes-compact-v1"
_RECIPE_SCHEMA: Final[str] = "comma-round-recipes-v1"

Position = tuple[Literal["Entry", "Near"], int, int, int]
SectorKey = tuple[int, Position]
Visit = Callable[[PhysicalFragment | None, int], None]


@dataclass(frozen=True, slots=True)
class SourceStopObservation:
    """Exact candidate first stop and the queried offset from its source."""

    source: int
    terminal: int
    duration: int
    cut_offset: int
    elapsed_decades: int
    stop_exponent: int
    fork_digit: int


def sector_program_from_record(
    record: Mapping[str, object],
) -> tuple[SectorKey, Sector]:
    """Read one literal record in the native finite-sector renderer's format."""
    if type(record) is not dict:
        raise ValueError("sector record must be an exact object")
    fields = cast(dict[str, object], record)
    kind = fields.get("kind")
    common = {
        "kind",
        "phase",
        "leading",
        "delta",
        "headroom",
        "germ_duration",
        "germ_displacement",
    }
    expected = common | (
        {"offset", "period", "cycle_length", "entry_displacement"}
        if kind == "Entry"
        else set[str]()
    )
    if kind not in ("Entry", "Near") or set(fields) != expected:
        raise ValueError("invalid sector record shape")

    def number(name: str) -> int:
        value = fields[name]
        if type(value) is not int or value < 0:
            raise ValueError(f"sector {name} must be a natural number")
        return value

    def array(name: str) -> tuple[int, ...]:
        value = fields[name]
        if not is_object_list(value) or any(
            type(item) is not int or item < 0 for item in value
        ):
            raise ValueError(f"sector {name} must be a natural-number array")
        return tuple(cast(list[int], value))

    phase, leading, delta = number("phase"), number("leading"), number("delta")
    if phase >= 924:
        raise ValueError("sector phase is outside the period")
    headroom, germ = number("headroom"), number("germ_duration")
    near = array("germ_displacement")
    if kind == "Entry":
        offset = number("offset")
        sector: Sector = EntrySector(
            leading,
            delta,
            offset,
            phase,
            headroom,
            number("period"),
            number("cycle_length"),
            germ,
            array("entry_displacement"),
            near,
        )
        return (phase, ("Entry", leading, delta, offset)), sector
    sector = NearSector(leading, delta, headroom, germ, near)
    return (phase, ("Near", leading, delta, headroom)), sector


@dataclass(frozen=True, slots=True)
class DescriptorStep:
    """One Stop, Cross or Next node in a flattened descriptor candidate."""

    source: Position
    action: Literal["Stop", "Cross", "Next"]
    successor: Position | None = None


@dataclass(frozen=True, slots=True)
class RoundRecipeCandidate:
    """A decoded proposal with a digest, not a kernel admission."""

    rounds: Mapping[SectorKey, tuple[DescriptorStep, ...]]
    programs: Mapping[SectorKey, Sector]
    artifact_sha256: str


def _compact_natural(value: object) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("compact recipe coordinates must be natural numbers")
    return value


def _compact_table(value: object) -> tuple[int, ...]:
    if not is_object_list(value):
        raise ValueError("compact displacement table must be an array")
    return tuple(map(_compact_natural, value))


def _compact_program(phase: int, raw: object) -> tuple[Position, Sector]:
    if not is_object_list(raw) or not raw:
        raise ValueError("compact sector program must be a tagged array")
    tag = _compact_natural(raw[0])
    if tag == 0 and len(raw) == 10:
        leading, delta, offset, headroom, period, width, germ = map(
            _compact_natural, raw[1:8]
        )
        entry = EntrySector(
            leading,
            delta,
            offset,
            phase,
            headroom,
            period,
            width,
            germ,
            _compact_table(raw[8]),
            _compact_table(raw[9]),
        )
        return ("Entry", leading, delta, offset), entry
    if tag == 1 and len(raw) == 6:
        leading, delta, headroom, germ = map(_compact_natural, raw[1:5])
        return ("Near", leading, delta, headroom), NearSector(
            leading, delta, headroom, germ, _compact_table(raw[5])
        )
    raise ValueError("invalid compact sector program")


Round = tuple[DescriptorStep, ...]
Recipe = tuple[Round, Mapping[SectorKey, Sector]]


def parse_compact_round(row: object) -> tuple[SectorKey, Recipe]:
    """Decode one independently authenticated compact action round."""
    programs: dict[SectorKey, Sector] = {}
    if not is_object_list(row) or len(row) != 3:
        raise ValueError("compact recipe round must be a three-field array")
    phase = _compact_natural(row[0])
    raw_programs: object = row[1]
    crossing: object = row[2]
    if (
        phase >= 924
        or not is_object_list(raw_programs)
        or not 1 <= len(raw_programs) <= 9
    ):
        raise ValueError("invalid compact recipe phase or sector count")
    sources: list[Position] = []
    for raw in raw_programs:
        source, program = _compact_program(phase, raw)
        if sources and source[1] <= sources[-1][1]:
            raise ValueError("compact descriptor sectors do not increase")
        program_key = (phase, source)
        programs[program_key] = program
        sources.append(source)
    steps = [
        DescriptorStep(source, "Next", successor)
        for source, successor in pairwise(sources)
    ]
    terminal = sources[-1]
    if crossing is None:
        steps.append(DescriptorStep(terminal, "Stop"))
    else:
        offset = _compact_natural(crossing)
        if terminal[1] != 9 or offset > 98:
            raise ValueError("invalid compact decade crossing")
        steps.append(DescriptorStep(terminal, "Cross", ("Entry", 1, 1, offset)))
    key = (phase, sources[0])
    return key, (tuple(steps), MappingProxyType(programs))


def parse_compact_round_recipes(
    record: Mapping[str, object],
) -> RoundRecipeCandidate:
    """Reconstruct the checked descriptor using its ordered program sources."""
    if (
        tuple(record) != ("schema", "rounds")
        or record["schema"] != COMPACT_RECIPE_SCHEMA
    ):
        raise ValueError("unsupported compact descriptor recipe schema")
    rows = record["rounds"]
    if not is_object_list(rows) or not 1 <= len(rows) <= 4096:
        raise ValueError("invalid compact recipe round count")

    rounds: dict[SectorKey, Round] = {}
    programs: dict[SectorKey, Sector] = {}
    for row in rows:
        key, (steps, local) = parse_compact_round(row)
        if key in rounds:
            raise ValueError("duplicate compact descriptor round")
        rounds[key] = steps
        for program_key, program in local.items():
            if programs.setdefault(program_key, program) != program:
                raise ValueError("conflicting compact sector programs")

    return RoundRecipeCandidate(
        MappingProxyType(rounds),
        MappingProxyType(programs),
        sha256(canonical_json_bytes(record, sort_keys=False)).hexdigest(),
    )


def _position(record: object) -> Position:
    if type(record) is not dict:
        raise ValueError("descriptor chart must be an object")
    fields = cast(dict[str, object], record)
    kind = fields.get("kind")
    if kind not in ("Entry", "Near"):
        raise ValueError("descriptor chart kind is invalid")
    field = "offset" if kind == "Entry" else "headroom"
    if set(fields) != {"kind", "leading", "delta", field}:
        raise ValueError("descriptor chart fields are invalid")
    leading, delta, final = fields["leading"], fields["delta"], fields[field]
    if (
        type(leading) is not int
        or leading < 0
        or type(delta) is not int
        or delta < 0
        or type(final) is not int
        or final < 0
    ):
        raise ValueError("descriptor chart values must be natural numbers")
    if (
        not 1 <= leading <= 9
        or (kind == "Entry" and final > 98)
        or (kind == "Near" and not 1 <= final <= 540)
    ):
        raise ValueError("descriptor chart is outside its finite domain")
    return (
        ("Entry", leading, delta, final)
        if kind == "Entry"
        else ("Near", leading, delta, final)
    )


def parse_round_recipes_candidate(payload: bytes) -> RoundRecipeCandidate:
    """Decode bounded diagnostic recipe bytes without granting authority."""
    record = decode_future_candidate_json(payload)
    if set(record) != {"schema", "rounds"} or record["schema"] != _RECIPE_SCHEMA:
        raise ValueError("unsupported descriptor recipe schema")
    if (json.dumps(record, separators=(",", ":"), ensure_ascii=True) + "\n").encode(
        "ascii"
    ) != payload:
        raise ValueError("descriptor recipe bytes are not compact canonical JSON")
    rows = record["rounds"]
    if not is_object_list(rows) or not rows or len(rows) > 4096:
        raise ValueError("descriptor recipe round count is invalid")
    rounds: dict[SectorKey, tuple[DescriptorStep, ...]] = {}
    programs: dict[SectorKey, Sector] = {}
    for row in rows:
        if type(row) is not dict:
            raise ValueError("descriptor round fields are invalid")
        record = cast(dict[str, object], row)
        if set(record) != {
            "phase",
            "source",
            "descriptor",
            "programs",
        }:
            raise ValueError("descriptor round fields are invalid")
        phase = record["phase"]
        if type(phase) is not int or not 0 <= phase < 924:
            raise ValueError("descriptor round phase is invalid")
        source = _position(record["source"])
        key = (phase, source)
        if key in rounds:
            raise ValueError("descriptor round is duplicated")
        raw_programs = record["programs"]
        if not is_object_list(raw_programs):
            raise ValueError("descriptor programs must be an array")
        steps: list[DescriptorStep] = []
        node = record["descriptor"]
        while True:
            if type(node) is not dict or len(steps) >= 4096:
                raise ValueError("descriptor tree is invalid or too deep")
            branch = cast(dict[str, object], node)
            action = branch.get("op")
            if action not in ("Stop", "Cross", "Next"):
                raise ValueError("descriptor operation is invalid")
            fields = (
                {"op", "source"}
                | ({"successor"} if action != "Stop" else set[str]())
                | ({"tail"} if action == "Next" else set[str]())
            )
            if set(branch) != fields:
                raise ValueError("descriptor node fields are invalid")
            position = _position(branch["source"])
            successor = _position(branch["successor"]) if action != "Stop" else None
            if action == "Stop":
                steps.append(DescriptorStep(position, "Stop"))
                break
            if action == "Cross":
                steps.append(DescriptorStep(position, "Cross", successor))
                break
            steps.append(DescriptorStep(position, "Next", successor))
            node = branch["tail"]
        if not steps or steps[0].source != source or len(raw_programs) != len(steps):
            raise ValueError("descriptor source or program count differs")
        for step, raw in zip(steps, raw_programs, strict=True):
            if type(raw) is not dict:
                raise ValueError("sector record must be an exact object")
            program_key, program = sector_program_from_record(
                cast(dict[str, object], raw)
            )
            if program_key != (phase, step.source):
                raise ValueError("finite program differs from its descriptor source")
            if program_key in programs and programs[program_key] != program:
                raise ValueError("conflicting finite programs")
            programs[program_key] = program
        if any(
            step.action == "Next" and step.successor != following.source
            for step, following in zip(steps, steps[1:], strict=False)
        ):
            raise ValueError("descriptor successor differs from its tail")
        rounds[key] = tuple(steps)
    return RoundRecipeCandidate(
        MappingProxyType(rounds),
        MappingProxyType(programs),
        sha256(payload).hexdigest(),
    )


def _chart_value(
    source: Position, exponent: int, charge_bits: Callable[[int], None]
) -> int:
    return _chart_cut(source, exponent, charge_bits).value()


def descriptor_chart_value(
    source: Position, exponent: int, charge_bits: Callable[[int], None]
) -> int:
    """Read the exact integer represented by one authenticated chart address."""
    return _chart_value(source, exponent, charge_bits)


def _validate_chart(source: Position) -> None:
    kind, leading, delta, offset = source
    if (
        kind not in ("Entry", "Near")
        or any(type(v) is not int or v < 0 for v in (leading, delta, offset))
        or not 1 <= leading <= 9
    ):
        raise ValueError("invalid descriptor chart")


def _chart_cut(
    source: Position, exponent: int, charge_bits: Callable[[int], None]
) -> SignedSourceCut:
    _validate_chart(source)
    kind, leading, delta, offset = source
    charge_bits(4 * (exponent + delta) + 1)
    if kind == "Entry":
        return SignedSourceCut(leading, exponent + delta, offset)
    return SignedSourceCut(leading + 1, exponent + delta, -offset)


def descriptor_duration_and_cut(
    steps: tuple[DescriptorStep, ...],
    programs: Mapping[SectorKey, Sector],
    exponent: int,
    cut: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Visit | None = None,
) -> tuple[int, int]:
    """Evaluate one bounded cut by the native Stop/Cross/Next fold equations."""
    duration, result = descriptor_decimal_cut(
        steps,
        programs,
        exponent,
        cut,
        charge_work=charge_work,
        charge_bits=charge_bits,
        visit=visit,
    )
    return duration, result.value()


def validated_descriptor_sectors(
    steps: tuple[DescriptorStep, ...],
    programs: Mapping[SectorKey, Sector],
    exponent: int,
    charge_work: Callable[[int], None],
) -> Iterable[tuple[DescriptorStep, Sector]]:
    """Check ordered joins and bind each descriptor node to its source chart."""
    if (
        type(steps) is not tuple
        or not steps
        or len(steps) > 4096
        or type(exponent) is not int
        or exponent < 5
    ):
        raise ValueError("invalid bounded descriptor request")
    phase = exponent % 924
    for index, step in enumerate(steps):
        charge_work(1)
        if type(step) is not DescriptorStep or step.action not in (
            "Stop",
            "Cross",
            "Next",
        ):
            raise ValueError("foreign descriptor node")
        final = index == len(steps) - 1
        if (final and step.action not in ("Stop", "Cross")) or (
            not final and step.action != "Next"
        ):
            raise ValueError("descriptor node order is invalid")
        if (step.action == "Stop") != (step.successor is None):
            raise ValueError("descriptor successor is inconsistent")
        if not final and step.successor != steps[index + 1].source:
            raise ValueError("descriptor successor does not match its tail")
        _validate_chart(step.source)
        sector = programs.get((phase, step.source))
        if type(sector) not in (EntrySector, NearSector):
            raise ValueError("descriptor has no exact sector program")
        assert sector is not None
        expected = (
            ("Entry", sector.leading, sector.delta, sector.offset)
            if isinstance(sector, EntrySector)
            else ("Near", sector.leading, sector.delta, sector.headroom)
        )
        if step.source != expected:
            raise ValueError("sector program does not match the chart")
        yield step, sector


def descriptor_decimal_cut(
    steps: tuple[DescriptorStep, ...],
    programs: Mapping[SectorKey, Sector],
    exponent: int,
    cut: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Visit | None = None,
    spatial: bool = False,
) -> tuple[int, DecimalSourceCut]:
    if type(cut) is not int or cut < 0:
        raise ValueError("invalid bounded descriptor request")
    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("descriptor request requires resource chargers")
    if visit is not None and not callable(visit):
        raise TypeError("descriptor visitor must be callable")
    durations: list[int] = []
    sectors: list[Sector] = []
    for _, sector in validated_descriptor_sectors(
        steps, programs, exponent, charge_work
    ):
        duration, _ = sector_decimal_cut(
            sector, exponent, 0, charge_work=charge_work, charge_bits=charge_bits
        )
        durations.append(duration)
        sectors.append(sector)
    total = sum(durations) + sum(step.action != "Stop" for step in steps)
    if cut > total:
        raise ValueError("cut exceeds descriptor duration")
    remaining = cut
    for step, sector, duration in zip(steps, sectors, durations, strict=True):
        taken = min(remaining, duration)
        if visit is not None and taken:
            source_value = _chart_value(step.source, exponent, charge_bits)
            visit(PhysicalFragment(source_value, sector.leading, taken), taken)
        if remaining <= duration:
            _, result = sector_decimal_cut(
                sector,
                exponent,
                remaining,
                charge_work=charge_work,
                charge_bits=charge_bits,
                spatial=spatial,
            )
            return total, result
        remaining -= duration + 1
        if visit is not None:
            visit(None, 1)
        if step.action == "Cross":
            assert step.successor is not None
            return total, _chart_cut(step.successor, exponent, charge_bits)
    raise AssertionError("descriptor cut did not terminate")


def source_cycle_stop_observation(
    rounds: Iterable[Recipe],
    expected_source: Position,
    exponent: int,
    cut_offset: int,
    crossings: int,
    fork: int,
    selected: str,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
) -> SourceStopObservation:
    """Complete one boundary's checked-shape recipes only for a clock request."""
    from number_compiler.sequences.comma.arithmetic import comma_children

    total = 0
    source_value = _chart_value(expected_source, exponent, charge_bits)
    terminal = 0
    for number, (recipe, programs) in enumerate(rounds):
        if (
            type(recipe) is not tuple
            or not recipe
            or recipe[0].source != expected_source
        ):
            raise ValueError("source-cycle clock has a mismatched round source")
        crossing = number < crossings
        if recipe[-1].action != ("Cross" if crossing else "Stop"):
            raise ValueError("source-cycle clock has an invalid round terminal")
        duration, _ = descriptor_duration_and_cut(
            recipe,
            programs,
            exponent,
            0,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        _, terminal = descriptor_duration_and_cut(
            recipe,
            programs,
            exponent,
            duration,
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        total += duration
        if crossing:
            successor = recipe[-1].successor
            if successor is None or successor[:3] != ("Entry", 1, 1):
                raise ValueError("source-cycle clock has an invalid crossing")
            expected_source = ("Entry", 1, 0, successor[3])
            exponent += 1
    selected_source: Position = (
        ("Near", fork - 1, 0, 1) if selected == "N" else ("Entry", fork, 0, 0)
    )
    children = comma_children(terminal)
    slot = 0 if selected == "N" else 1
    if len(children) != 2 or children[slot] != _chart_value(
        selected_source, exponent, charge_bits
    ):
        raise ValueError("source-cycle clock stop has an invalid ordered fork")
    if cut_offset > total:
        raise ValueError("source-cycle clock cut exceeds first stop")
    return SourceStopObservation(
        source_value, terminal, total, cut_offset, crossings, exponent, fork
    )


def _check_selected_fork(
    terminal: DecimalSourceCut, slot: int, selected: SignedSourceCut
) -> None:
    from number_compiler.sequences.comma.arithmetic import (
        comma_children,
        sector_child_increments,
    )

    if (
        isinstance(terminal, SignedSourceCut)
        and 2 <= terminal.coefficient <= 9
        and terminal.exponent >= 2
        and 0 < -terminal.correction
        and (-terminal.correction).bit_length() <= 3 * terminal.exponent
    ):
        increments = sector_child_increments(
            terminal.coefficient - 1, terminal.correction % 10, -terminal.correction
        )
        if len(increments) == 2 and selected == SignedSourceCut(
            terminal.coefficient,
            terminal.exponent,
            terminal.correction + increments[slot],
        ):
            return
    children = comma_children(terminal.value())
    if len(children) != 2 or children[slot] != selected.value():
        raise ValueError("source-cycle terminal does not match its ordered fork")


def source20_cycle_nth_program_candidate(
    cycle: object,
    descriptors: Mapping[tuple[str, int, int], tuple[tuple[DescriptorStep, ...], ...]],
    programs: Mapping[SectorKey, Sector],
    prelude_rounds: tuple[tuple[DescriptorStep, ...], ...],
    index: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    visit: Visit | None = None,
    observe_stop: Callable[[SourceStopObservation], None] | None = None,
    prefix_cut: Callable[[int, Visit | None], int],
) -> int:
    """Read an untrusted cycle through proposed sector programs and round recipes."""
    from number_compiler.sequences.comma.source_cycle_candidate import (
        SourceCycleCandidate,
    )

    if type(cycle) is not SourceCycleCandidate or type(index) is not int or index < 0:
        raise ValueError("invalid source-cycle program query")

    def prelude(number: int, _source: Position) -> Recipe:
        if type(prelude_rounds) is not tuple or len(prelude_rounds) != 6:
            raise ValueError("source20 has missing prelude round recipes")
        return prelude_rounds[number], programs

    def rounds_for(row: SourceCycleRow, _source: Position) -> Iterable[Recipe]:
        rounds = descriptors.get(row.key)
        if type(rounds) is not tuple or len(rounds) != row.crossings + 1:
            raise ValueError("source-cycle has missing round recipes")
        return ((recipe, programs) for recipe in rounds)

    return source20_cycle_cut_from_blocks(
        index,
        charge_work=charge_work,
        charge_bits=charge_bits,
        prefix_cut=prefix_cut,
        prelude=prelude,
        cycle=lambda: cycle,
        rounds_for=rounds_for,
        visit=visit,
        observe_stop=observe_stop,
    ).value()


def source20_cycle_cut_from_blocks(
    index: int,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
    prefix_cut: Callable[[int, Visit | None], int],
    prelude: Callable[[int, Position], Recipe],
    cycle: Callable[[], SourceCycleCandidate],
    rounds_for: Callable[[SourceCycleRow, Position], Iterable[Recipe]],
    visit: Visit | None = None,
    observe_stop: Callable[[SourceStopObservation], None] | None = None,
    spatial: bool = False,
) -> DecimalSourceCut:
    """Evaluate the exact writer while obtaining only its visited action blocks."""
    from number_compiler.sequences.comma.arithmetic import comma_children

    if not callable(charge_work) or not callable(charge_bits):
        raise TypeError("source-cycle program query requires resource chargers")
    if (visit is not None and not callable(visit)) or (
        observe_stop is not None and not callable(observe_stop)
    ):
        raise TypeError("source-cycle observers must be callable")
    if not callable(prefix_cut):
        raise TypeError("source-cycle prefix evaluator must be callable")

    initial_index = index
    if index <= 1939:
        prefix_value = prefix_cut(index, visit)
        if observe_stop is not None:
            observe_stop(
                SourceStopObservation(20, 19999999918, 412987858, index, 5, 10, 2)
            )
        return SignedSourceCut(0, 0, prefix_value)
    if visit is not None:
        if prefix_cut(1939, visit) != 100003:
            raise ValueError("source20 compiled prefix has the wrong endpoint")
    index -= 1939
    offsets = (3, 68, 79, 90, 27, 47)
    durations = (17204, 179836, 1782971, 17371823, 176242784, 217391301)
    endpoints = (1000068, 10000079, 100000090, 1000000027, 10000000047, 19999999918)
    for number, offset in enumerate(offsets):
        exponent = 5 + number
        source: Position = ("Entry", 1, 0, offset)
        recipe, programs = prelude(number, source)
        if type(recipe) is not tuple or not recipe or recipe[0].source != source:
            raise ValueError("source20 prelude round has the wrong source")
        final = number == 5
        if recipe[-1].action != ("Stop" if final else "Cross"):
            raise ValueError("source20 prelude round has the wrong terminal action")
        duration, endpoint = descriptor_duration_and_cut(
            recipe,
            programs,
            exponent,
            durations[number],
            charge_work=charge_work,
            charge_bits=charge_bits,
        )
        if duration != durations[number] or endpoint != endpoints[number]:
            raise ValueError("source20 prelude round does not match the exact receipt")
        if index <= duration:
            result = descriptor_decimal_cut(
                recipe,
                programs,
                exponent,
                index,
                charge_work=charge_work,
                charge_bits=charge_bits,
                visit=visit,
                spatial=spatial,
            )[1]
            if observe_stop is not None:
                observe_stop(
                    SourceStopObservation(
                        20, 19999999918, 412987858, initial_index, 5, 10, 2
                    )
                )
            return result
        if visit is not None:
            descriptor_duration_and_cut(
                recipe,
                programs,
                exponent,
                duration,
                charge_work=charge_work,
                charge_bits=charge_bits,
                visit=visit,
            )
        index -= duration
    children = comma_children(endpoints[-1])
    if children != (19999999999, 20000000000):
        raise ValueError("source20 first fork does not have the exact ordered children")
    if visit is not None:
        visit(None, 1)
    index -= 1
    if index == 0 and observe_stop is None:
        return SignedSourceCut(0, 0, children[0])
    exponent = 10
    cycle_rows = cycle().rows
    cycle_index = 0
    while True:
        row = cycle_rows[cycle_index]
        if row.phase != exponent % 924:
            raise ValueError("source-cycle phase differs from the physical exponent")
        row_index = index
        row_exponent = exponent
        source = (
            ("Near", row.digit - 1, 0, 1)
            if row.kind == "N"
            else ("Entry", row.digit, 0, 0)
        )
        boundary_source: Position = source
        for number, (recipe, programs) in enumerate(rounds_for(row, boundary_source)):
            charge_work(1)
            if type(recipe) is not tuple or not recipe or recipe[0].source != source:
                raise ValueError("source-cycle round has the wrong chart source")
            last = recipe[-1]
            crossing = number < row.crossings
            if last.action != ("Cross" if crossing else "Stop"):
                raise ValueError("source-cycle round has the wrong terminal action")
            duration, start = descriptor_decimal_cut(
                recipe,
                programs,
                exponent,
                0,
                charge_work=charge_work,
                charge_bits=charge_bits,
            )
            if start != _chart_cut(source, exponent, charge_bits):
                raise ValueError(
                    "source-cycle sector starts at a different chart value"
                )
            if index <= duration:
                result = descriptor_decimal_cut(
                    recipe,
                    programs,
                    exponent,
                    index,
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                    visit=visit,
                    spatial=spatial,
                )[1]
                if observe_stop is not None:
                    observe_stop(
                        source_cycle_stop_observation(
                            rounds_for(row, boundary_source),
                            boundary_source,
                            row_exponent,
                            row_index,
                            row.crossings,
                            row.fork,
                            row.selected,
                            charge_work,
                            charge_bits,
                        )
                    )
                return result
            if visit is not None:
                descriptor_duration_and_cut(
                    recipe,
                    programs,
                    exponent,
                    duration,
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                    visit=visit,
                )
            if crossing:
                index -= duration
                successor = last.successor
                if successor is None or successor[:3] != ("Entry", 1, 1):
                    raise ValueError(
                        "source-cycle crossing has an invalid entry successor"
                    )
                exponent += 1
                source = ("Entry", 1, 0, successor[3])
            else:
                terminal = descriptor_decimal_cut(
                    recipe,
                    programs,
                    exponent,
                    duration,
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                )[1]
                selected: Position = (
                    ("Near", row.fork - 1, 0, 1)
                    if row.selected == "N"
                    else ("Entry", row.fork, 0, 0)
                )
                selected_cut = _chart_cut(selected, exponent, charge_bits)
                slot = 0 if row.selected == "N" else 1
                _check_selected_fork(terminal, slot, selected_cut)
                if visit is not None:
                    visit(None, 1)
                index -= duration + 1
                if index == 0 and observe_stop is None:
                    return selected_cut
                cycle_index = (cycle_index + 1) % len(cycle_rows)

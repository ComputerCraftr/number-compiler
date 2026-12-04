"""Bounded ordered boundary quotient over source-issued reflected collars."""

from __future__ import annotations

from dataclasses import dataclass

from .shared_band_compiler import PERIOD

CONTEXT = 46
FIRST_INDEX = 12
LAST_INDEX = 30
OUTPUT_WIDTH = 8 * (LAST_INDEX - FIRST_INDEX + 1)
MAX_CLASSES = 1440


def packed_two_tick_aperture(source: int, units: int, width: int, quiet: int) -> bytes:
    """Apply both ordered decimal sweeps to byte-spaced physical digits."""
    carry = ((source + 3 * units) >> 3) & units
    doubled = 2 * (source - 5 * carry)
    first = (doubled << 16) | (carry << 8)
    # The first sweep has one new position at either edge.
    first_units = (units << 16) | 0x101
    first_carry = ((first + 3 * first_units) >> 3) & first_units
    first_doubled = 2 * (first - 5 * first_carry)
    result = (first_doubled >> (8 * (quiet + 1))) | (first_carry >> (8 * quiet))
    return (result & ((1 << (8 * width)) - 1)).to_bytes(width, "little")


@dataclass(frozen=True, slots=True)
class HermiteGraph:
    """Compact source-bound phase binding and ordered quotient responses."""

    payload: bytes
    states: int
    edges: int
    classes: int


def ordered_boundary_observation(
    phase: int, word: bytes, growth: tuple[int, ...]
) -> bytes:
    now = growth[phase % 4]
    previous = growth[(phase - 1) % 4]
    output = bytearray()
    for j in range(FIRST_INDEX, LAST_INDEX + 1):
        x, y = word[j - now : j + 2 - now]
        b = word[j - 1] // 2 + 5 * (word[j] % 2)
        c = word[j] // 2 + 5 * (word[j + 1] % 2)
        output.extend((x, y, int(y >= 5), b, c, int(b >= 5), now, previous))
    return bytes(output)


def _intern(signatures: list[object]) -> tuple[list[int], int]:
    identities: dict[object, int] = {}
    result = [identities.setdefault(key, len(identities)) for key in signatures]
    return result, len(identities)


def compile_hermite_graph(
    parent: bytes,
    growth: tuple[int, ...],
    initial: tuple[bytes, bytes],
    *,
    max_states: int,
    max_edges: int,
    max_rounds: int,
) -> HermiteGraph:
    """Check all decimal inlets and retain the exact ordered future quotient."""
    if (
        len(parent) != 4 * PERIOD
        or len(growth) != 4
        or any(bit not in (0, 1) for bit in growth)
        or any(bit not in (0, 1) for bit in growth)
        or any(len(word) != CONTEXT for word in initial)
        or any(digit > 9 for digit in parent + initial[0] + initial[1])
    ):
        raise ValueError("malformed Hermite source guard")
    words = tuple(parent[4 * i : 4 * i + 4] for i in range(PERIOD))
    states = [(0, initial[0]), (1, initial[1])]
    lookup = {state: i for i, state in enumerate(states)}
    successors: list[tuple[int, int]] = []
    edges = 0
    units = ((1 << (8 * (CONTEXT + 3))) - 1) // 255
    for phase, word in states:
        quiet = 1 - growth[phase % 4]
        source = int.from_bytes(words[phase][-2:] + word, "little")
        low = packed_two_tick_aperture(source, units, CONTEXT + 2, quiet)
        high = packed_two_tick_aperture(
            source | (5 << (8 * (CONTEXT + 2))),
            units,
            CONTEXT + 2,
            quiet,
        )
        targets: list[int] = []
        for exterior in range(10):
            if edges >= max_edges:
                raise ValueError("Hermite closure edge budget exceeded")
            edges += 1
            result = low if exterior < 5 else high
            if quiet and result[1] != words[(phase + 2) % PERIOD][-1]:
                targets.append(-1)
                continue
            state = ((phase + 2) % PERIOD, result[2:])
            index = lookup.get(state)
            if index is None:
                if len(states) >= max_states:
                    raise ValueError("Hermite closure state budget exceeded")
                index = len(states)
                lookup[state] = index
                states.append(state)
            targets.append(index)
        if len(set(targets[:5])) != 1 or len(set(targets[5:])) != 1:
            raise ValueError("Hermite inlet correction is not rectangular")
        if targets[0] < 0 and targets[5] < 0:
            raise ValueError("Hermite guard has no admitted successor")
        successors.append((targets[0], targets[5]))
    outputs = [
        ordered_boundary_observation(phase, word, growth) for phase, word in states
    ]
    groups, classes = _intern(list(outputs))
    if classes > MAX_CLASSES:
        raise ValueError("Hermite output quotient exceeds its class budget")
    for _ in range(max_rounds):
        signatures: list[object] = [
            (groups[i], groups[a] if a >= 0 else -1, groups[b] if b >= 0 else -1)
            for i, (a, b) in enumerate(successors)
        ]
        refined, count = _intern(signatures)
        if count > MAX_CLASSES:
            raise ValueError("Hermite future quotient exceeds its class budget")
        if count == classes:
            if refined != groups:
                raise ValueError("Hermite quotient indexing is inconsistent")
            break
        groups, classes = refined, count
    else:
        raise ValueError("Hermite refinement budget exceeded")

    # Per-phase positive support: compare exact minima and maxima for every
    # output coefficient. A scalar congruence or a signed weight is insufficient.
    lower: list[bytearray | None] = [None] * PERIOD
    upper: list[bytearray | None] = [None] * PERIOD
    phase_class: list[int | None] = [None] * PERIOD
    class_output: list[bytes | None] = [None] * classes
    class_edges: list[tuple[int, int] | None] = [None] * classes
    for i, (phase, _) in enumerate(states):
        output, group = outputs[i], groups[i]
        if lower[phase] is None:
            lower[phase], upper[phase] = bytearray(output), bytearray(output)
            phase_class[phase] = group
        else:
            lo, hi = lower[phase], upper[phase]
            assert lo is not None and hi is not None
            for j, value in enumerate(output):
                lo[j] = min(lo[j], value)
                hi[j] = max(hi[j], value)
            if phase_class[phase] != group:
                raise ValueError("Hermite pointed future splits at a physical phase")
        a, b = successors[i]
        edge = (groups[a] if a >= 0 else -1, groups[b] if b >= 0 else -1)
        if class_output[group] is None:
            class_output[group], class_edges[group] = output, edge
        elif class_output[group] != output or class_edges[group] != edge:
            raise ValueError("Hermite ordered successor binding changed")
    if any(
        lo is None or hi is None or lo != hi
        for lo, hi in zip(lower, upper, strict=True)
    ):
        raise ValueError("Hermite pointed support is empty or non-singleton")
    if (
        any(group is None for group in phase_class)
        or any(x is None for x in class_output)
        or any(x is None for x in class_edges)
    ):
        raise ValueError("Hermite quotient omitted a source or output")
    phase_bytes = b"".join(
        int(group).to_bytes(2, "little") for group in phase_class if group is not None
    )
    output_bytes = b"".join(item for item in class_output if item is not None)
    edge_bytes = b"".join(
        (a + 1).to_bytes(2, "little") + (b + 1).to_bytes(2, "little")
        for item in class_edges
        if item is not None
        for a, b in (item,)
    )
    return HermiteGraph(
        classes.to_bytes(2, "little") + phase_bytes + output_bytes + edge_bytes,
        len(states),
        edges,
        classes,
    )

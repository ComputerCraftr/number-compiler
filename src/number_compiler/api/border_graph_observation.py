"""Demand-only finite border graphs with source-bound first edge evidence."""

from __future__ import annotations

from number_compiler.api.json_output import json_integers
from number_compiler.api.output_schema import JsonValue
from number_compiler.api.query_types import CollatzTermQuery, ReverseAddTermQuery
from number_compiler.arithmetic.automata.strong_components import cyclic_components


def _candidate(
    scope: str, graph: dict[int, tuple[int, ...]], bound: int
) -> dict[str, object]:
    """Two input letters per state, including distinct letters with equal targets."""
    if len(graph) > bound or any(len(row) > 2 for row in graph.values()):
        raise ValueError("border graph exceeds its declared finite domain")
    components = sorted(cyclic_components(graph), key=min)
    return {
        "scope": scope,
        "states": len(graph),
        "edges": sum(map(len, graph.values())),
        "state_bound": bound,
        "edge_bound": 2 * bound,
        # At most bound refinement rounds over two inputs, then linear SCC visits.
        "work_bound": 2 * bound * bound + 90 * bound,
        "physical_repeat_certified": False,
        "components": [
            {
                "identifier": index,
                "states": sorted(group),
                "exits": [
                    (i, j) for i in sorted(group) for j in graph[i] if j not in group
                ],
            }
            for index, group in enumerate(components)
        ],
    }


def _collatz(seed: int) -> tuple[dict[str, object], dict[str, object]]:
    from number_compiler.sequences.collatz.carry_boundary.border_identity import (
        selector_guard_for,
    )
    from number_compiler.sequences.collatz.carry_boundary.joint_radix_border import (
        JointRadix6Source,
        border_crt_moore,
    )

    machine = border_crt_moore()
    candidate = _candidate(
        "Collatz CRT lift-bit selector", dict(enumerate(machine.successors)), 160
    )
    candidate["successors_by_lift_bit"] = machine.successors
    source = JointRadix6Source.from_source(seed)
    initial = machine.control(source)
    identity = source.candidate_family
    if identity != machine.outputs[initial]:
        raise ValueError("source and CRT quotient disagree on the selected border")
    lift = seed // 160 % 2
    return candidate, {
        "status": "available",
        "scope": "literal seed selector and first accelerated edge",
        "initial": initial,
        "lift_bit": lift,
        "target": machine.successors[initial][lift],
        "selector": identity.observation() if identity is not None else None,
        "selector_admitted": identity is not None
        and selector_guard_for(identity).admits_source(seed),
        "repeat_certified": False,
    }


def _reverse_add(seed: int) -> tuple[dict[str, object], dict[str, object]]:
    from number_compiler.arithmetic.carry.carry_monoid import scan_carry_automaton
    from number_compiler.arithmetic.fields.radix import digits_lsd
    from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
        BorderTile,
        border_bilateral_port,
        one_digit_graph,
    )
    from number_compiler.sequences.reverse_add.carry_boundary.pair_field import (
        pair_field_from_digits,
    )

    graph = one_digit_graph()
    ids = {state: i for i, state in enumerate(sorted(graph))}
    candidate = _candidate(
        "decimal Q19 one-digit carry ports",
        {
            ids[state]: tuple(ids[target] for target, _, _ in row)
            for state, row in graph.items()
        },
        26,
    )
    candidate["borders"] = tuple(ids)
    candidate["edges_by_source"] = [
        [(ids[target], carry, growth) for target, carry, growth in graph[state]]
        for state in ids
    ]
    digits = digits_lsd(seed, 10)
    if len(digits) < 3:
        return candidate, {
            "status": "unavailable",
            "reason": "one-digit ports require a nonempty middle",
        }
    border = (digits[-1], digits[0])
    middle = scan_carry_automaton(pair_field_from_digits(digits)[1:-1])
    edge = border_bilateral_port(BorderTile(1, *border)).for_middle(middle.final_effect)
    return candidate, {
        "status": "available",
        "scope": "literal seed bilateral carry",
        "border": border,
        "initial": ids.get(border),
        "high_carry": edge.high_carry,
        "growth": edge.growth,
        "target": ids[edge.target.high, edge.target.low],
        "repeat_certified": False,
    }


def border_observation(
    query: CollatzTermQuery | ReverseAddTermQuery,
) -> dict[str, JsonValue]:
    if query.index or query.seed.bit_length() > 4096:
        raise ValueError("border SCC requires --nth 0 and at most 4096 seed bits")
    if isinstance(query, ReverseAddTermQuery):
        if query.base != 10:
            raise ValueError("Q19 border SCC requires decimal reverse/add")
        candidate, source = _reverse_add(query.seed)
    else:
        candidate, source = _collatz(query.seed)
    return json_integers(
        {"candidate": candidate, "source_guard": source, "execution_authority": False}
    )

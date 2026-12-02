"""Read a bounded physical component of the issued factor evidence."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.resources.ledger import ResourceLedger

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.cli_types import SpecialObservationOptions
    from number_compiler.sequences.power_numbers.factored_quotient import (
        FactoredQuotient,
    )
    from number_compiler.sequences.power_numbers.theorem_query import (
        SpecialTheoremResolution,
    )


def _demand_recipe(
    resolution: SpecialTheoremResolution, options: SpecialObservationOptions
) -> FactoredQuotient | None:
    if resolution.quotient_factor is not None:
        return resolution.quotient_factor
    from number_compiler.sequences.power_numbers.certificate import (
        FERMAT_FIVE_BINOMIAL_METHOD,
    )

    if resolution.projection_method != FERMAT_FIVE_BINOMIAL_METHOD:
        return None
    # The preissued Fermat decision keeps its normal authority. Only an
    # explicit spatial demand asks for its independently issued predecessor.
    from number_compiler.sequences.power_numbers.factored_quotient import (
        fermat_predecessor_quotient,
    )
    from number_compiler.sequences.power_numbers.predecessor_source import (
        PredecessorTerm,
        predecessor_recipe,
        predecessor_source,
    )

    recipe = predecessor_recipe(
        (
            PredecessorTerm(predecessor_source(3, 2, k=1), 1, False),
            PredecessorTerm(predecessor_source(3, 1, k=1), -1, False),
        )
    )
    return fermat_predecessor_quotient(
        resolution.parameter,
        recipe,
        max_candidate_bits=options.max_candidate_bits,
        max_products=options.max_factor_products,
    )


def factored_quotient_band(
    context: QueryContext,
    resolution: SpecialTheoremResolution,
    options: SpecialObservationOptions,
    coordinates: tuple[int, ...],
) -> list[dict[str, object]]:
    """Project ordered raw bit bands through one issued source and reader."""
    component = coordinates[0] if len(coordinates) % 2 else 0
    coordinates = coordinates[1:] if len(coordinates) % 2 else coordinates
    bands = tuple(zip(coordinates[::2], coordinates[1::2], strict=True))
    evidence = _demand_recipe(resolution, options)
    if evidence is None or evidence.source_recipe is None:
        return [
            {"status": "unavailable", "start": start, "count": count}
            for start, count in bands
        ]
    evidence.validate()
    if (
        evidence.parameter != resolution.parameter
        or evidence.family != resolution.family
    ):
        raise ValueError("factor band has foreign quotient evidence")
    terms = evidence.source_recipe.terms
    if component >= len(terms):
        raise ValueError("quotient band component was not issued by this factor source")
    term = terms[component]
    source = term.source
    if all(start + count > source.length for start, count in bands):
        return [
            {"status": "unavailable", "start": start, "count": count}
            for start, count in bands
        ]

    from number_compiler.sequences.power_numbers.predecessor_tiles import (
        PredecessorTileReader,
    )

    ledger = ResourceLedger(
        context.compiler.max_context_nodes, context.compiler.max_cache_entries
    )
    packets: list[dict[str, object]] = []
    with PredecessorTileReader(source, ledger) as reader:
        for start, count in bands:
            if start + count > source.length:
                packets.append(
                    {"status": "unavailable", "start": start, "count": count}
                )
                continue
            before = dict(ledger.counters)
            packed = reader.read_band(start, count)
            packet: dict[str, object] = {
                "status": "available",
                "coordinate": "raw-predecessor-lsd-first",
                "source_component": component,
                "source_components": len(terms),
                "coefficient_sign": term.sign,
                "coefficient_reflected": term.reflected,
                "source_degree": source.degree,
                "source_shift": source.shift,
                "source_period": source.period_length,
                "source_level": source.k,
                "source_length": source.length,
                "start": start,
                "count": count,
                "packed_bits": packed,
                "work": {
                    name: value - before.get(name, 0)
                    for name, value in ledger.counters.items()
                    if "predecessor_" in name and value != before.get(name, 0)
                },
            }
            if resolution.quotient_factor is None:
                packet["source_acquisition"] = {
                    "products": evidence.products,
                    "source_actions": evidence.source_actions,
                }
            packets.append(packet)
    return packets

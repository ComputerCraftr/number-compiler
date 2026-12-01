"""Project selected physical widths or a weighted mod-nine Hermite coefficient."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.api.observation_types import (
    ObservationId,
    OptionSpec,
    OptionValueKind,
)
from number_compiler.arithmetic.automata.hasse_phase import WidthChannel

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.output_schema import JsonValue
    from number_compiler.api.query_types import (
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        ReverseAddTermQuery,
    )
    from number_compiler.arithmetic.automata.hasse_phase import (
        LucasPhaseDemand,
        SelectedWidth,
    )

_HASSE = (ObservationId.ARITHMETIC_HASSE,)
PHASE_OPTIONS = (
    ("hasse_mask", OptionSpec(0, _HASSE, help="required binary Lucas tick bits")),
    ("cartier_forbidden", OptionSpec(0, _HASSE, help="excluded binary tick bits")),
    (
        "hasse_channel",
        OptionSpec(
            "width",
            _HASSE,
            value_kind=OptionValueKind.CHOICE,
            choices=(*tuple(channel.value for channel in WidthChannel), "harmonic"),
            help="selected net width, births, shrinks, or weighted Hermite coefficient",
        ),
    ),
)
PHASE_FIELDS = tuple(name for name, _ in PHASE_OPTIONS)


@dataclass(frozen=True, slots=True)
class ReversalHermiteCoefficient:
    """Coefficient vector in increasing degree over F2[z]/(z^6 + z^3 + 1)."""

    coefficients: tuple[int, ...]


def project_selected_phase(
    query: DoubleReverseTermQuery | FiveReverseTermQuery | ReverseAddTermQuery,
    demand: LucasPhaseDemand,
    channel: str,
) -> SelectedWidth | ReversalHermiteCoefficient:
    """Ask the existing decimal source for one selected response."""
    from number_compiler.api.query_types import (
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        ReverseAddTermQuery,
    )

    if not isinstance(
        query, (DoubleReverseTermQuery, FiveReverseTermQuery, ReverseAddTermQuery)
    ):
        raise TypeError("selected phase requires a decimal reversal term query")
    if isinstance(query, ReverseAddTermQuery) and query.base != 10:
        raise ValueError("selected phase requires decimal reverse/add")
    if query.index != demand.horizon:
        raise ValueError("selected phase horizon must match the query index")
    if channel == "harmonic":
        from number_compiler.arithmetic.automata.hasse_phase import hermite_ninth_root

        # Decimal reversal preserves residue mod nine. Reverse/add has gain two.
        gain = 5 if isinstance(query, FiveReverseTermQuery) else 2
        return ReversalHermiteCoefficient(
            hermite_ninth_root(demand, query.seed % 9, gain)
        )

    width_channel = WidthChannel(channel)
    if isinstance(query, ReverseAddTermQuery):
        from number_compiler.sequences.reverse_add.execution.selected_pair_width import (
            selected_pair_width,
        )

        return selected_pair_width(
            query.seed, demand, width_channel, max_steps=9, max_state_bits=4096
        )
    if isinstance(query, DoubleReverseTermQuery):
        from number_compiler.sequences.double_reverse.selected_width import (
            selected_c0_width,
        )

        issuer = selected_c0_width
    else:
        from number_compiler.sequences.five_reverse.selected_width import (
            selected_paired_width,
        )

        issuer = selected_paired_width
    return issuer(
        query.seed,
        demand,
        width_channel,
        max_steps=query.max_steps,
        max_state_bits=query.max_state_bits,
    )


def observe_selected_phase(context: QueryContext) -> dict[str, JsonValue]:
    from number_compiler.api.cli_types import (
        DoubleReverseObservationOptions,
        FiveReverseObservationOptions,
        ReverseAddObservationOptions,
    )
    from number_compiler.api.observation_adapters import publish_observation
    from number_compiler.api.observation_types import OutputStatus
    from number_compiler.api.query_types import (
        DoubleReverseTermQuery,
        FiveReverseTermQuery,
        ReverseAddTermQuery,
    )
    from number_compiler.arithmetic.automata.hasse_phase import LucasPhaseDemand

    query, options = context.request.execution, context.request.observations
    if not isinstance(
        query, (DoubleReverseTermQuery, FiveReverseTermQuery, ReverseAddTermQuery)
    ):
        raise TypeError("selected phase requires a reversal term query")
    if not isinstance(
        options,
        (
            DoubleReverseObservationOptions,
            FiveReverseObservationOptions,
            ReverseAddObservationOptions,
        ),
    ):
        raise TypeError("selected phase requires reversal observation options")
    demand = LucasPhaseDemand(
        query.index, options.hasse_mask, options.cartier_forbidden
    )
    response = project_selected_phase(query, demand, options.hasse_channel)
    packet: dict[str, object] = {
        "channel": options.hasse_channel,
        "hasse_mask": demand.required,
        "cartier_forbidden": demand.forbidden,
    }
    if isinstance(response, ReversalHermiteCoefficient):
        packet["field"] = "GF(2)[z]/(z^6+z^3+1)"
        packet["hermite_coefficients"] = response.coefficients
    else:
        packet["physical_admission_steps"] = response.physical_admission_steps
        packet["physical_post_admission_steps"] = response.physical_post_admission_steps
        if response.physical_admission_digits is not None:
            packet["physical_admission_digits"] = response.physical_admission_digits
        if response.source_port_layers is not None:
            packet["source_port_layers"] = response.source_port_layers
        if response.source_guard_nodes is not None:
            packet["source_guard_nodes"] = response.source_guard_nodes
        if response.residue_mod9 is None:
            packet["status"] = OutputStatus.UNAVAILABLE.value
            packet["reason"] = response.reason
        else:
            packet["residue_mod9"] = response.residue_mod9
    return publish_observation(context, ObservationId.ARITHMETIC_HASSE, packet)

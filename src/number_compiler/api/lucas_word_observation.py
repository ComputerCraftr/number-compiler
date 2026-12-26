"""Primality observation for exact forward Rule 60 and Rule 90 sources."""

from typing import TYPE_CHECKING

from number_compiler.api.cli_types import SpecialObservationOptions
from number_compiler.api.observation_adapters import (
    admit_noop as admit_noop,
)
from number_compiler.api.observation_adapters import (
    observation_options,
    publish_observation,
)
from number_compiler.api.observation_adapters import (
    prepare_noop as prepare_noop,
)
from number_compiler.api.observation_types import ObservationId
from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.sequences.power_numbers.numbers import FermatNumberSpec

if TYPE_CHECKING:
    from number_compiler.api.cli_context import QueryContext
    from number_compiler.api.observation_adapters import Packet


def observe_lucas_primality(context: "QueryContext", name: ObservationId) -> "Packet":
    """Resolve only this source's factor-product or bounded Fermat theorem."""
    if name not in (
        ObservationId.NUMBER_THEORY_PRIMALITY,
        ObservationId.NUMBER_THEORY_FACTOR,
    ):
        raise ValueError("unsupported Lucas word observation")
    from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler

    options = observation_options(context, SpecialObservationOptions)
    face = MaskedFace(context.request.index)
    owner = CanonicalSequenceCompiler()
    result = (
        owner.resolve_rule60_primality(
            face, max_candidate_bits=options.max_candidate_bits
        )
        if context.request.family is FamilyId.RULE60
        else owner.resolve_rule90_primality(
            face, max_candidate_bits=options.max_candidate_bits
        )
    )
    factor = result.factor
    symbolic = (
        {"family": "fermat", "index": factor.index}
        if isinstance(factor, FermatNumberSpec)
        else factor
    )
    status: str = "not_applicable" if result.status == "unit" else result.status
    if name is ObservationId.NUMBER_THEORY_FACTOR:
        status = (
            "available"
            if factor is not None
            else "not_applicable"
            if result.status in ("unit", "prime")
            else "unknown"
            if result.status == "unknown"
            else "not_found"
        )
    return publish_observation(
        context,
        name,
        {
            "status": status,
            "classification": result.status,
            "rule": result.rule,
            "method": result.method,
            "factor": symbolic,
        },
    )

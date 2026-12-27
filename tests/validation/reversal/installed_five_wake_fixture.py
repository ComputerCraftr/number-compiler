"""Trace the finite pair-width issuer in the installed interpreter."""

import json
import sys
from collections.abc import Callable
from unittest.mock import patch

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.arithmetic.automata.slp_interval import (
    SLPNodeArena,
    equal_padded_slp_intervals,
)
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_execute_slp
from number_compiler.sequences.five_reverse import wake_cone_return as cone
from number_compiler.sequences.five_reverse.term import FiveReverseTerm

seed, ticks = int(sys.argv[1]), int(sys.argv[2])
calls = {"producer": 0, "comparisons": 0, "comparison_work": 0}
issued: list[list[int]] = []


def comparison(
    arena: SLPNodeArena,
    left: int,
    right: int,
    left_start: int,
    right_start: int,
    count: int,
    *,
    max_work: int,
    on_work: Callable[[], None],
) -> bool:
    calls["comparisons"] += 1

    def charge() -> None:
        calls["comparison_work"] += 1
        on_work()

    return equal_padded_slp_intervals(
        arena,
        left,
        right,
        left_start,
        right_start,
        count,
        max_work=max_work,
        on_work=charge,
    )


projection_name = "_select_verified_wake_cone_pair_width"
with FiveReverseTerm(seed, 0, max_steps=ticks + 12, max_state_bits=8192) as owner:
    before = owner.resource_ledger.entries, owner.resource_ledger.nodes
    with (
        patch.object(
            cone, "padded_h_execute_slp", wraps=padded_h_execute_slp
        ) as producer,
        patch.object(cone, "equal_padded_slp_intervals", side_effect=comparison),
        patch.object(
            cone, projection_name, wraps=getattr(cone, projection_name)
        ) as projection,
        patch.object(
            FiveReverseTerm, "_next", side_effect=AssertionError("chronological step")
        ),
        patch.object(
            FiveReverseTerm,
            "materialize",
            side_effect=AssertionError("materialized endpoint"),
        ),
    ):
        selected = owner.selected_pair_width(
            LucasPhaseDemand(ticks), WidthChannel.WIDTH
        )
    calls["producer"] = producer.call_count
    for call in projection.call_args_list:
        receipt = call.args[1]
        assert isinstance(receipt, cone.FiveWakeConeComparison)
        issued.append([receipt.compared_high_digits, receipt.comparison_work])
    after = owner.resource_ledger.entries, owner.resource_ledger.nodes
    counters = owner.resource_ledger.counters
    print(
        json.dumps(
            {
                "residue": selected.residue_mod9,
                "source_width": selected.physical_admission_digits,
                "layers": selected.source_port_layers,
                "calls": calls,
                "issued": issued,
                "before": before,
                "after": after,
                "packed_digits": counters.get(
                    "reflected_strip_contact_packed_digits", 0
                ),
                "contact_digits": counters.get(
                    "reflected_strip_contact_source_digits", 0
                ),
                "wake_digits": counters.get("reflected_strip_wake_source_digits", 0),
                "wake_admissions": counters.get("reflected_strip_wake_admissions", 0),
                "transitions": counters.get("reflected_h_primitive_transitions", 0),
                "cones": counters.get("reflected_h_computed_cones", 0),
                "joins": counters.get("five_reverse_prefix_port_compositions", 0),
            }
        )
    )

"""Check a public width demand against its installed Q19 source owner."""

from unittest.mock import patch

from number_compiler.sequences.reverse_add.carry_boundary.q19_conditional_stencil import (
    GuardedPairStencil,
)
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def main() -> None:
    seed = int("12345" + "9" * 512 + "00001")
    endpoint = seed
    for _ in range(4):
        endpoint += int(str(endpoint)[::-1])

    with patch.object(
        GuardedPairStencil,
        "carry_at",
        side_effect=AssertionError("source carry was folded a second time"),
    ):
        term = ReverseAddPoweredTerm(seed, 4)
        assert term.width() == len(str(endpoint))
        counters = term.resource_ledger.counters
        assert counters["reverse_q19_border_width_publications"] == 1
        assert counters["reverse_q19_border_control_source_pair_inspections"] >= 1
        assert counters.get("recursive_output_stream_emitted_digits", 0) == 0


if __name__ == "__main__":
    main()

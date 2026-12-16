"""Exercise the last charged operation on each installed physical inlet."""

from dataclasses import replace

from number_compiler.arithmetic.automata.mixed_radix_carry import compile_carry_support
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.double_reverse import (
    DOUBLE_REVERSE_C0_DIAGONAL_REFUSALS,
)
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    EVEN_CUT,
    ODD_CUT,
    C0PointedDemand,
)
from number_compiler.sequences.double_reverse.diagonal_c0_aperture import (
    diagonal_kernel,
    issue_diagonal_inlet,
)


def check_refusals() -> None:
    kernel = diagonal_kernel()
    assert kernel is not None
    table = compile_carry_support(60_000).table
    for shape, start, source, native_cap, cap in (
        (ODD_CUT, 9, bytes((2, 4, 3, 7, 1)), 2_459_615, 2_463_717),
        (EVEN_CUT, 10, bytes((2, 4, 7, 8, 4)), 2_205_305, 2_209_412),
    ):
        demand = C0PointedDemand(1, shape.anchor, 0, 4096, 4096)
        ledger = ResourceLedger(10000, 20000)
        assert (
            issue_diagonal_inlet(
                replace(demand, max_state_bits=4095), shape, ledger, cap, kernel
            )
            is None
        )
        assert not ledger.counters and ledger.nodes == ledger.entries == 0
        args = (source, table, shape.anchor - start, shape.inlet)
        empty, refused, below = kernel(*args, native_cap - 1)
        assert refused and type(empty) is bytes and empty == b""
        assert below[-2] < native_cap
        assert issue_diagonal_inlet(demand, shape, ledger, cap - 1, kernel) is None
        assert ledger.counters[DOUBLE_REVERSE_C0_DIAGONAL_REFUSALS] == 1
        assert ledger.nodes == ledger.entries == 0
        packed, refused, at = kernel(*args, native_cap)
        assert not refused and packed and at[-2:] == (native_cap, 4096)
        assert below[:7] == at[:7]
        result = issue_diagonal_inlet(demand, shape, ledger, cap, kernel)
        assert result is not None and result.packed_digits == packed
        assert result.charged_cells == cap and result.live_payload_bits == 4096
        assert ledger.nodes == ledger.entries == 0


if __name__ == "__main__":
    check_refusals()

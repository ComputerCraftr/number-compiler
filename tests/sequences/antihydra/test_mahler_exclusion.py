"""Independent finite guard controls for the streamed exclusion summary."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_exclusion import finite_exclusion
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)


def test_strict_exit_bounds_and_ties() -> None:
    for bits in range(1, 8):
        failures: dict[int, int] = {}
        for seed in range(1, 1 << bits):
            for tick in range(1, 21):
                if MahlerJointFutureAction.from_source_prefix(seed, tick).guard.empty:
                    failures[seed] = tick
                    break
        for depth in range(bits, 2 * bits + 2):
            for limit in (depth, 20):
                ledger = ResourceLedger()
                result = finite_exclusion(
                    bits, depth, limit, max_work=1000000, ledger=ledger
                )
                eligible = {i: t for i, t in failures.items() if depth < t <= limit}
                assert result["positive_count"] == (1 << bits) - 1 - sum(
                    t <= depth for t in failures.values()
                )
                assert result["unresolved"] == result["positive_count"] - len(eligible)
                assert result["first_exit"] == min(eligible.values(), default=0)
                last = max(eligible.values(), default=0)
                assert result["last_exit"] == last
                assert result["last_seed"] == min(
                    (i for i, t in eligible.items() if t == last), default=0
                )
                assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("field", "value"),
    [
        (3, 999),  # foreign right capacity
        (9, 2048),  # table setup without a lookup
        (10, 1),  # lookup without construction
        (11, 1),  # jump without a lookup
        (12, 0),  # missing continuation work
        (12, 1500),  # scalar cost exceeds the entire receipt
    ],
)
def test_foreign_packed_receipt(
    monkeypatch: pytest.MonkeyPatch, field: int, value: int
) -> None:
    from types import SimpleNamespace

    def invalid(*args: object) -> tuple[int, ...]:
        receipt = [52, 70, 60, 60, 19, 29, 149, 0, 1278, 0, 0, 0, 680]
        receipt[field] = value
        return tuple(receipt)

    monkeypatch.setattr(
        "number_compiler.kernels.native_continuant_module",
        lambda: SimpleNamespace(mahler_range=invalid),
    )
    ledger = ResourceLedger()
    with pytest.raises(ArithmeticError, match="receipt"):
        finite_exclusion(12, 18, 190, max_work=10000, ledger=ledger)
    assert ledger.nodes == ledger.entries == 0

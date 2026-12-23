"""Cold joined-cut factor compilation and bounded diagonal source admission."""

from dataclasses import replace
from random import Random

import pytest

from number_compiler.arithmetic.automata import mixed_radix_carry
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse import packed_c0_aperture
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    EVEN_CUT,
    ODD_CUT,
    C0PointedDemand,
    C0PointedOwner,
)
from number_compiler.sequences.double_reverse.diagonal_c0_aperture import (
    diagonal_kernel,
)
from number_compiler.sequences.double_reverse.joined_cut_source import joined_projection
from tests.validation.reversal.test_reflected_boundary_closure import literal_snapshots


def test_local_carry_count_factor() -> None:
    support = mixed_radix_carry.compile_carry_support(60_000)
    assert 0 < support.work <= 60_000
    for residue in range(1, 32):
        for binary in range(1, 4):
            qs: set[int] = set()
            ss: set[int] = set()
            for r in range(5):
                for h in range(2):
                    if residue >> r & binary >> h & 1:
                        q, s = divmod(2 * r + h, 5)
                        qs.add(q)
                        ss.add(s)
            assert support.table[4 * residue + binary] == (
                sum(1 << (5 + q) for q in qs) | sum(1 << s for s in ss)
            )
    # Two assignments give the same carry q=0. A GF(2) support test
    # would cancel it; the lifted count retains the carry.
    assert support.table[4 + 3] >> 5 == 1
    with pytest.raises(BlockContextBudgetExceeded):
        mixed_radix_carry.compile_carry_support(support.work - 1)


def _native() -> object:
    kernel = diagonal_kernel()
    if kernel is None:
        pytest.skip("native C0 diagonal extension is not built")
    return kernel


@pytest.mark.requires_native
def test_diagonal_native_source_and_real_budget_refusal() -> None:
    call = diagonal_kernel()
    if call is None:
        pytest.skip("native C0 diagonal extension is not built")
    support = mixed_radix_carry.compile_carry_support(60_000)
    random = Random(415)
    ticks = {9 + 2 * random.randrange(4, 1500) for _ in range(35)}
    ticks |= {10 + 2 * random.randrange(4, 1500) for _ in range(35)}
    ticks |= {ODD_CUT.anchor, EVEN_CUT.anchor}
    rows = literal_snapshots(1, ticks)
    for tick in sorted(ticks):
        start = 9 if tick % 2 else 10
        seed = b"\x02\x04\x03\x07\x01" if start == 9 else b"\x02\x04\x07\x08\x04"
        size = min(len(rows[tick]), 425 if start == 9 else 434)
        packed, refused, stats = call(
            seed, support.table, tick - start, size, C0_CELL_CAP
        )
        assert not refused
        assert tuple(
            (packed[i // 2] >> (4 * (i % 2))) & 15 for i in range(size)
        ) == tuple(map(int, rows[tick][::-1][:size]))
        assert stats[-1] == 4096
        assert stats[-2] <= C0_CELL_CAP
    seed = b"\x02\x04\x03\x07\x01"
    exact, refused, stats = call(seed, support.table, 9958, 425, C0_CELL_CAP)
    assert exact and not refused
    lost, refused, limited = call(seed, support.table, 9958, 425, stats[-2] - 1)
    assert not lost and refused and limited[-2] < stats[-2]
    bad = bytes((1,)) + support.table[1:]
    with pytest.raises(ValueError, match="extent"):
        call(seed, bad, 9958, 425, C0_CELL_CAP)


@pytest.mark.requires_native
def test_cold_joined_path_uses_compiled_carry_factors(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _native()

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("chronological aperture or endpoint reopened")

    for name in ("issue_packed_c0_aperture", "_quartet", "_fused_quartet"):
        monkeypatch.setattr(packed_c0_aperture, name, forbidden)
    demand = C0PointedDemand(1, ODD_CUT.anchor, 0, 4096, 4096)
    odd, even = (
        C0PointedOwner(
            replace(demand, generation=shape.anchor),
            max_nodes=10000,
            max_cache_entries=20000,
        )
        for shape in (ODD_CUT, EVEN_CUT)
    )
    tick = 11695
    x = odd.acquire_rail(tick, C0_CELL_CAP)
    assert x is not None
    y = even.acquire_rail(tick + 1, C0_CELL_CAP - x.cells)
    assert y is not None
    result = joined_projection(tick, x, y)
    assert (result.width, result.low_pair, result.high_pair) == (5847, (8, 6), (2, 1))
    assert (result.low_incoming_carry, result.high_incoming_carry) == (0, 1)
    assert 0 < x.cells + y.cells <= C0_CELL_CAP
    for owner in (odd, even):
        counters = owner.ledger.counters
        assert counters[keys.DOUBLE_REVERSE_C0_CARRY_FACTOR_WORK] == 4083
        assert "double_reverse_c0_carry_cauchy_evals" not in counters
        assert "double_reverse_c0_carry_separator" not in counters
        assert counters.get(keys.DOUBLE_REVERSE_C0_CARRY_DIRECT_STEPS, 0) in (0, 168)
        assert counters[keys.DOUBLE_REVERSE_C0_DIAGONAL_TILES] > 0
        assert counters.get(keys.DOUBLE_REVERSE_C0_PACKED_QUARTETS, 0) == 0
        assert counters[keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS] <= 4096
        assert owner.ledger.peak_nodes <= 10000
        metrics = collect_ledger_metrics(owner.ledger)
        assert (
            metrics.resource_audit_complete and metrics.forbidden_future_payloads == 0
        )
    limited = C0PointedOwner(demand, max_nodes=10000, max_cache_entries=20000)
    assert limited.acquire_rail(tick, x.cells - 1) is None
    assert (
        not limited.has_result and limited.ledger.nodes == limited.ledger.entries == 0
    )

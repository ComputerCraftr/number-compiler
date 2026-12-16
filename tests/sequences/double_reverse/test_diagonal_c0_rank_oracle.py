"""Independent diagonal atlas geometry and resource boundary controls."""

from pathlib import Path

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0_CELL_CAP,
    ODD_CUT,
    C0PointedDemand,
)
from number_compiler.sequences.double_reverse.diagonal_c0_aperture import (
    issue_diagonal_inlet,
)
from tests.support.native_cpp import run_cpp_control


@pytest.mark.validation
def test_all_c0_ranks_and_partial_supports_against_literal(tmp_path: Path) -> None:
    fixture = Path(__file__).with_name("native_c0_rank_oracle.cpp")
    native = fixture.resolve().parents[3] / "src/number_compiler/kernels/native_reverse"
    run_cpp_control(fixture, tmp_path / fixture.stem, includes=(native,))


def test_native_exception_releases_workspace() -> None:
    ledger = ResourceLedger(max_nodes=10000, max_cache_entries=20000)
    demand = C0PointedDemand(1, ODD_CUT.anchor, 0, 4096, 4096)

    def fail(
        _source: bytes, _support: bytes, _ticks: int, _count: int, _cap: int
    ) -> tuple[bytes, bool, tuple[int, int, int, int, int, int, int, int, int]]:
        raise RuntimeError("injected atlas failure")

    with pytest.raises(RuntimeError, match="injected atlas failure"):
        issue_diagonal_inlet(demand, ODD_CUT, ledger, C0_CELL_CAP, fail)
    assert ledger.nodes == ledger.entries == 0

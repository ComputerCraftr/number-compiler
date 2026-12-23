"""Native arc controls on the authenticated Z8 source and its fourth crossing."""

from dataclasses import replace

import pytest

from number_compiler.kernels import native_comma_decimal_module
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_clock_locator import clock_sector
from number_compiler.sequences.comma.source_descriptor_candidate import (
    Position,
    SectorKey,
    validated_descriptor_sectors,
)
from number_compiler.sequences.comma.weighted_index_locator import (
    native_sector_clock,
    weighted_arc_callable,
)
from tests.sequences.comma.support.powered_index_access import lease


def _ignore(_: int) -> None:
    pass


@pytest.mark.requires_native
@pytest.mark.parametrize("wrap", [0, 1])
def test_z8_fourth_crossing_native_arc_bound_to_source(wrap: int) -> None:
    kernel = native_comma_decimal_module()
    arc = weighted_arc_callable(kernel)
    if arc is None:
        pytest.skip("optional comma weighted native extension is absent")
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        with lease(owner).checked_index() as source:
            rows = [
                row
                for row in source.clock_cycle(_ignore).rows
                if row.key == ("Z", 8, 1)
            ]
            assert len(rows) == 1
            assert (rows[0].crossings, rows[0].fork, rows[0].selected) == (9, 2, "N")
            exponent = 925 + 924 * wrap
            chart: Position = ("Entry", 8, 0, 0)
            for crossing in range(5):
                key: SectorKey = (exponent % 924, chart)
                with source.clock_recipe(key, _ignore) as (steps, programs):
                    sectors = tuple(
                        validated_descriptor_sectors(steps, programs, exponent, _ignore)
                    )
                    if crossing == 4:
                        assert exponent == 929 + 924 * wrap
                        assert chart == ("Entry", 1, 0, 3)
                        for step, sector in sectors:
                            native_work: list[int] = []
                            native_bits: list[int] = []
                            portable_work: list[int] = []
                            portable_bits: list[int] = []
                            native = native_sector_clock(
                                arc,
                                step,
                                sector,
                                exponent,
                                native_work.append,
                                native_bits.append,
                            )
                            portable = clock_sector(
                                sector,
                                exponent,
                                portable_work.append,
                                portable_bits.append,
                            )
                            assert native == portable
                            assert (native_work, native_bits) == (
                                portable_work,
                                portable_bits,
                            )
                        first, sector = sectors[0]
                        assert first.successor is not None
                        kind, leading, delta, offset = first.successor
                        wrong = replace(
                            first, successor=(kind, leading, delta, offset + 1)
                        )
                        with pytest.raises(PermissionError, match="ordered receiver"):
                            native_sector_clock(
                                arc, wrong, sector, exponent, _ignore, _ignore
                            )
                    final = steps[-1]
                    assert final.action == "Cross" and final.successor is not None
                    kind, leading, delta, offset = final.successor
                    exponent += delta
                    chart = (kind, leading, 0, offset)
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0

"""The native local arc is consumed only through an admitted source receipt."""

from dataclasses import replace
from types import ModuleType

import pytest

from number_compiler.kernels import native_comma_decimal_module
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_clock_locator import clock_sector
from number_compiler.sequences.comma.source_descriptor_candidate import (
    validated_descriptor_sectors,
)
from number_compiler.sequences.comma.weighted_index_locator import _native_sector_clock
from tests.sequences.comma.support.powered_index_access import lease


def _ignore(_: int) -> None:
    pass


def test_native_arc_consumes_source_bound_ordered_sectors() -> None:
    kernel = native_comma_decimal_module()
    if kernel is None or not hasattr(kernel, "weighted_arc"):
        pytest.skip("optional comma weighted native extension is absent")
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        owner.require_certified_public_prefix()
        with lease(owner).checked_index() as source:
            row = source.clock_cycle(_ignore).rows[0]
            position = ("Near", row.digit - 1, 0, 1)
            with source.clock_recipe((10, position), _ignore) as (steps, programs):
                sectors = tuple(
                    validated_descriptor_sectors(steps, programs, 10, _ignore)
                )
                assert len(sectors) == 9
                for step, sector in sectors:
                    native_work: list[int] = []
                    native_bits: list[int] = []
                    plain_work: list[int] = []
                    plain_bits: list[int] = []
                    native = _native_sector_clock(
                        kernel, step, sector, 10, native_work.append, native_bits.append
                    )
                    plain = clock_sector(
                        sector, 10, plain_work.append, plain_bits.append
                    )
                    assert native == plain
                    assert (native_work, native_bits) == (plain_work, plain_bits)
                first_step, first_sector = sectors[0]
                changed = replace(first_step, successor=("Entry", 2, 0, 90))
                with pytest.raises(PermissionError, match="ordered receiver"):
                    _native_sector_clock(
                        kernel, changed, first_sector, 10, _ignore, _ignore
                    )

                fake = ModuleType("forged_weighted_arc")

                def forged(*args: int) -> tuple[int, ...]:
                    receipt = list(kernel.weighted_arc(*args))
                    receipt[5] += 1
                    return tuple(receipt)

                fake.weighted_arc = forged
                with pytest.raises(PermissionError, match="source geometry"):
                    _native_sector_clock(
                        fake, first_step, first_sector, 10, _ignore, _ignore
                    )

                def forged_elapsed(*args: int) -> tuple[int, ...]:
                    receipt = list(kernel.weighted_arc(*args))
                    receipt[11] += 1
                    return tuple(receipt)

                fake.weighted_arc = forged_elapsed
                for step, sector in sectors[:2]:
                    with pytest.raises(PermissionError, match="elapsed weight"):
                        _native_sector_clock(fake, step, sector, 10, _ignore, _ignore)

                def refuse(_: int) -> None:
                    raise RuntimeError("work budget")

                with pytest.raises(RuntimeError, match="work budget"):
                    _native_sector_clock(
                        kernel, first_step, first_sector, 10, refuse, _ignore
                    )
    finally:
        owner.close()
    assert owner.ledger.nodes == owner.ledger.entries == 0


def test_powered_source_locator_dispatch_matches_portable(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.automata.slp import SLPArena
    from number_compiler.sequences.comma import native_tile_receiver

    kernel = native_comma_decimal_module()
    if kernel is None or not hasattr(kernel, "weighted_arc"):
        pytest.skip("optional comma weighted native extension is absent")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC", "1")
    values: list[tuple[int, ...]] = []
    for backend in (None, kernel):
        monkeypatch.setattr(
            native_tile_receiver,
            "native_decimal_kernel",
            lambda backend=backend: backend,
        )
        arena = SLPArena()
        root = arena.word((0,) * 925 + (1,))
        owner = RankFreeCommaTerm.from_index_grammar(arena, root, shared_cache=False)
        try:
            values.append(owner.read_digit_band(0, 16))
            work = owner.ledger.counters
            assert (work.get("comma_weighted_native_arcs", 0) > 0) is (
                backend is not None
            )
            assert work.get("comma_writer_completions", 0) == 0
        finally:
            owner.close()
        assert owner.ledger.nodes == owner.ledger.entries == 0
    assert values[0] == values[1]

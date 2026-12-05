"""Shared exact controls for source-bound powered Comma queries."""

from collections.abc import Callable
from fractions import Fraction

from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from tests.sequences.comma.support import powered_index_access as access
from tests.support.report_values import object_record


def clock_origin(
    cut: CycleEntryCut,
    work: Callable[[int], None],
    bits: Callable[[int], None],
) -> tuple[Fraction, Fraction, Fraction]:
    receipt = cut.clock_receipt(charge_work=work, charge_bits=bits)
    assert len(receipt) == 5
    base, _, _, scale, constant = receipt
    origin = Fraction(
        base.numerator_scale * 10**929 + base.numerator_offset, base.denominator
    )
    return origin, scale, constant


def issued_clock_origin(
    owner: RankFreeCommaTerm, charge: Callable[[int], None]
) -> tuple[Fraction, Fraction, Fraction]:
    owner.require_certified_public_prefix()
    cut = access.lease(owner).cycle_entry_cut(
        2, ScaledEntryOffset(0, 0, 0), charge_work=charge, charge_bits=charge
    )
    assert cut is not None
    return clock_origin(cut, charge, charge)


def check_powered_packet(expected: object, actual: object) -> tuple[int, int, int]:
    old, new = object_record(expected), object_record(actual)
    old_info, new_info = object_record(old["info"]), object_record(new["info"])
    old["info"], new["info"] = old_info, new_info
    old_info.pop("metrics")
    metrics = object_record(new_info.pop("metrics"))
    work = object_record(object_record(metrics["execution_metrics"])["comma"])
    assert new == old
    assert new["value"] == str(10**929 + 3 + 46 * 1230)
    rounds, cycles, operations = (
        work[key]
        for key in ("index_round_decodes", "index_cycle_decodes", "operations")
    )
    assert type(rounds) is int and type(cycles) is int and type(operations) is int
    return rounds, cycles, operations

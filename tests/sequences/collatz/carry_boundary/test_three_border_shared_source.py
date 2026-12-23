"""Shared recognition does not expand the separate 6305 admission guards."""

from typing import cast

import pytest

from number_compiler.sequences.collatz.carry_boundary.border_carry_cylinder import (
    Border6305CarryCylinder,
)
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ConstantTail6305Ring,
    PeriodicTail6305Ring,
    ZeroTailFreeBorderRing,
)
from number_compiler.sequences.collatz.carry_boundary.border_pair_temporal_matrix import (
    upper_numerator_f5,
)
from number_compiler.sequences.collatz.carry_boundary.position_cycle_harmonics import (
    ZeroTailFree6305Orbit,
)
from number_compiler.sequences.collatz.carry_boundary.three_border_source import (
    is_three_border_source,
)


@pytest.mark.parametrize("source", [3, 13, 23, 63, 103, 1023])
def test_shared_source_arithmetic_preserves_receivers(source: int) -> None:
    upper = (3 * source + 1) // 10
    assert is_three_border_source(source)
    assert Border6305CarryCylinder.from_three_digit(source).upper_numerator == upper
    assert upper_numerator_f5(source) == upper % 5
    ring = ZeroTailFreeBorderRing.from_source(source)
    assert ring.return_capacity == ((source + 1) & -(source + 1)).bit_length() // 2 - 1
    assert ConstantTail6305Ring.from_source(source).source == source
    assert ZeroTailFree6305Orbit(source, 0).source == source


@pytest.mark.parametrize("source", [True, 0, -7, 4, 13.0, "13"])
def test_receivers_refuse_non_three_border_sources(source: object) -> None:
    assert not is_three_border_source(source)
    bad = cast("int", source)
    with pytest.raises(ValueError, match="carry requires"):
        Border6305CarryCylinder.from_three_digit(bad)
    with pytest.raises(ValueError, match="harmonic ring requires"):
        ZeroTailFreeBorderRing.from_source(bad)
    with pytest.raises(ValueError, match="constant-tail ring requires"):
        ConstantTail6305Ring.from_source(bad)
    with pytest.raises(ValueError, match="periodic ring requires"):
        PeriodicTail6305Ring.from_source(bad, (0, 1))
    with pytest.raises(ValueError, match="upper numerator phase"):
        upper_numerator_f5(bad)
    with pytest.raises(ValueError, match="orbit requires"):
        ZeroTailFree6305Orbit(bad, 0)


def test_shared_source_predicate_does_not_authorize_a_forged_capacity() -> None:
    with pytest.raises(ValueError, match="capacity disagrees"):
        ZeroTailFreeBorderRing(63, 100)

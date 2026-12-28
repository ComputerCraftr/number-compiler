"""Differential controls for guarded compressed propagate-run snaps."""

from itertools import product

import pytest

from number_compiler.arithmetic.carry.event_memory import pair_step_with_carry
from number_compiler.arithmetic.carry.finite_pair_transfer import maximal_propagate_snap


def test_compressed_snap_matches_the_shared_pair_transfer() -> None:
    observed: set[tuple[int, int, int]] = set()
    for base in range(2, 6):
        for length in range(6, 10):
            half = length // 2
            for left in product(range(2 * base - 1), repeat=half):
                if left[0] == 0:
                    continue
                for middle in range(2 * base - 1) if length % 2 else (None,):
                    source = left + (() if middle is None else (middle,)) + left[::-1]
                    target, birth, _carry = pair_step_with_carry(source, base)
                    for a in range(1, half):
                        for z in range(a + 1, half):
                            if not (
                                all(v == base - 1 for v in source[a:z])
                                and source[a - 1] != base - 1
                                and source[z] != base - 1
                            ):
                                continue
                            lo, hi = source[a - 1], source[z]
                            actual = maximal_propagate_snap(
                                base, length, a, z, lo, hi, birth
                            )
                            if a + birth == z:
                                assert actual is None
                                continue
                            assert actual is not None
                            start, stop, value, guaranteed = actual
                            observed.add((int(lo >= base), int(hi >= base), birth))
                            assert (start, stop) == (a + birth, z)
                            assert target[start:stop] == (value,) * (stop - start)
                            if guaranteed:
                                assert target[start - 1] != value
                                assert target[stop] != value
    assert observed == {
        (0, 0, 0),
        (0, 1, 0),
        (1, 0, 0),
        (1, 0, 1),
        (1, 1, 0),
        (1, 1, 1),
    }


def test_scalar_ports_cover_both_birth_values_and_all_flanks() -> None:
    for low, high, birth in product((0, 1), repeat=3):
        snap = maximal_propagate_snap(
            10, 14, 2, 5, 10 if low else 0, 10 if high else 0, birth
        )
        assert snap == (
            2 + birth,
            5,
            (9 + low) % 10 + (9 + high) % 10,
            bool(birth or low == high),
        )


def test_mixed_flanks_without_birth_can_weld() -> None:
    source = (1, 0, 1, 2, 2, 1, 0, 1)
    target, birth, _carry = pair_step_with_carry(source, 2)
    snap = maximal_propagate_snap(2, 8, 2, 3, 0, 2, birth)
    assert snap == (2, 3, 1, False)
    assert target[1:4] == (1, 1, 1)


def test_rejects_unproved_geometry_flanks_and_birth() -> None:
    for args in (
        (1, 10, 1, 3, 0, 0, 0),
        (10, 10, 0, 3, 0, 0, 0),
        (10, 10, 1, 5, 0, 0, 0),
        (10, 10, 1, 3, 9, 0, 0),
        (10, 10, 1, 3, 0, 19, 0),
        (10, 10, 1, 3, 0, 0, 2),
    ):
        with pytest.raises(ValueError):
            maximal_propagate_snap(*args)
    with pytest.raises(TypeError):
        maximal_propagate_snap(10, 10, 1, 3, 0, 0, True)
    assert maximal_propagate_snap(10, 10, 1, 2, 0, 0, 1) is None

"""Independent physical decimal controls for bounded powers-of-five faces."""

from math import comb

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.antihydra.mahler_cf_faces import pow5_faces


def literal_faces(k: int, s: int, seed: int) -> tuple[tuple[int, ...], ...]:
    rows = [[0] * 7 for _ in range(25)]
    period = 1 << (k - s)
    stride = 1 << (s - 2)
    modulus: int = 10**k
    for tick in range(period):
        value = pow(5, seed + stride * tick, modulus)
        pair = value // (modulus // 100)
        face = 5 * (pair // 20) + (pair % 10) // 2
        for order in range(7):
            rows[face][order] = (rows[face][order] + comb(tick, order)) % 65537
    return tuple(map(tuple, rows))


@pytest.mark.parametrize("k,s,seed", [(3, 2, 3), (5, 2, 7), (6, 4, 6), (7, 3, 9)])
def test_face_moments_match_physical_decimal(k: int, s: int, seed: int) -> None:
    expected = literal_faces(k, s, seed)
    got = pow5_faces(k, s, seed, -1, max_work=1_000_000, max_bytes=8_388_608)
    assert tuple(map(tuple, got["moments"])) == expected


@pytest.mark.parametrize("k,s,seed", [(2, 2, 2), (5, 1, 5), (5, 5, 5), (5, 2, 4)])
def test_invalid_source_guard(k: int, s: int, seed: int) -> None:
    with pytest.raises(ValueError):
        pow5_faces(k, s, seed, -1, max_work=100_000, max_bytes=1_000_000)


def test_one_face_keeps_all_orders() -> None:
    expected = literal_faces(6, 2, 8)
    for face in (0, 6, 12, 24):
        got = pow5_faces(6, 2, 8, face, max_work=1_000_000, max_bytes=8_388_608)
        assert tuple(map(tuple, got["moments"])) == (expected[face],)


def test_invalid_face_and_insufficient_work_refuse() -> None:
    with pytest.raises(ValueError):
        pow5_faces(5, 2, 5, 25, max_work=100_000, max_bytes=1_000_000)
    with pytest.raises(BlockContextBudgetExceeded):
        pow5_faces(5, 2, 5, -1, max_work=0, max_bytes=1_000_000)


@pytest.mark.parametrize("k,s,seed", [(5, 2, 5), (8, 3, 10)])
def test_shifted_origin_preserves_ordered_moments(k: int, s: int, seed: int) -> None:
    period = 1 << (k - s)
    stride = 1 << (s - 2)
    before = pow5_faces(k, s, seed, -1, max_work=1_000_000, max_bytes=8_388_608)
    after = pow5_faces(k, s, seed + stride, -1, max_work=1_000_000, max_bytes=8_388_608)
    modulus: int = 10**k
    initial_pair = pow(5, seed, modulus) // (modulus // 100)
    initial_face = 5 * (initial_pair // 20) + (initial_pair % 10) // 2
    for face in range(25):
        for order in range(7):
            previous = 0 if order == 0 else after["moments"][face][order - 1]
            left = (after["moments"][face][order] + previous) % 65537
            wrap = comb(period, order) if face == initial_face and order else 0
            assert left == (before["moments"][face][order] + wrap) % 65537

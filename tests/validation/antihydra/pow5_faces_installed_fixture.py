"""Compare installed split and inverse summation to decimal interval counts."""

from math import comb

from number_compiler.kernels import native_continuant_module
from number_compiler.sequences.antihydra.mahler_cf_faces import pow5_faces


def check_faces() -> None:
    native = native_continuant_module()
    assert native is not None
    for k, s in (
        (12, 5),
        (20, 5),
        (30, 10),
        (32, 11),
        (34, 11),
        (34, 12),
        (36, 12),
        (39, 13),
    ):
        packet = pow5_faces(k, s, 1000, -1, max_work=1_000_000, max_bytes=8_388_608)
        assert packet["method"] == "native-additive"
        rows = packet["moments"]
        # Every residue in this coset occurs exactly once. Count each padded
        # decimal interval without evaluating the index weights or sorting.
        counts = [0] * 25
        first = pow(5, 1000 - k, 1 << s)
        for d in range(100):
            lo = (d * (1 << k) + 99) // 100
            hi = ((d + 1) * (1 << k) + 99) // 100
            counts[5 * (d // 20) + (d % 10) // 2] += ((hi - 1 - first) >> s) - (
                (lo - 1 - first) >> s
            )
        assert [row[0] for row in rows] == [v % 65537 for v in counts]
        for j in range(7):
            assert (
                sum(row[j] for row in rows) % 65537 == comb(1 << (k - s), j + 1) % 65537
            )
        if k <= 30:
            other = native.pow5_faces(
                k, s, 1000, -1, 2, max(0, (k + 1) // 2 - s), 1_000_000, 8_388_608
            )
            assert other[:175] == tuple(v for row in rows for v in row)
    for k, expected in ((48, 171798692), (52, 2748779070)):
        count = sum(
            (((hi * (1 << k) + 99) // 100 - 2) >> 16)
            - (((lo * (1 << k) + 99) // 100 - 2) >> 16)
            for lo, hi in ((44, 46), (54, 56))
        )
        assert count == expected
        if k == 48:
            got = pow5_faces(k, 16, k, 12, max_work=1_000_000, max_bytes=80_000)
            assert got["moments"][0][0] == count % 65537
    for mode, split, work, capacity in (
        (1, 9, 1_000_000, 80_000),
        (2, 6, 1_000_000, 80_000),
        (1, 10, 1, 80_000),
        (1, 10, 1_000_000, 256),
    ):
        try:
            native.pow5_faces(30, 10, 1000, 12, mode, split, work, capacity)
        except ValueError:
            continue
        raise AssertionError("invalid split or budget accepted")


if __name__ == "__main__":
    check_faces()

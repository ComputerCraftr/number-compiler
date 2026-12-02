"""Isolated native continued-fraction controls."""

from __future__ import annotations

_MatrixEntries = tuple[int, int, int, int]


def _append_digit(entries: _MatrixEntries, digit: str) -> _MatrixEntries:
    a, b, c, d = entries
    coefficient = int(digit) + 1
    return a * coefficient + b, a, c * coefficient + d, c


def _literal_product(digits: str) -> _MatrixEntries:
    entries = (1, 0, 0, 1)
    for digit in digits:
        entries = _append_digit(entries, digit)
    return entries


def main() -> None:
    import importlib
    import random
    import struct

    native = importlib.import_module("number_compiler.kernels._cf_continuant")
    ordered_prefix_bank = native.ordered_prefix_bank
    ordered_product = native.ordered_product

    from number_compiler.arithmetic.fields.ordered_matrix import append_decimal_value

    rng = random.Random(43)
    for width in range(1, 17):
        values = [0, 1, 10**width - 1] + [rng.randrange(10**width) for _ in range(100)]
        if width == 2:
            values.extend(range(100))
        for value in values:
            bank = ordered_prefix_bank(value, width)
            assert type(bank) is bytes and len(bank) == 32 * (width + 1)
            expected = (1, 0, 0, 1)
            for cut, digit in enumerate(str(value).zfill(width)):
                assert struct.unpack_from("=4Q", bank, 32 * cut) == expected
                expected = _append_digit(expected, digit)
            assert struct.unpack_from("=4Q", bank, 32 * width) == expected
            assert ordered_product(value, width) == append_decimal_value(
                value, 10 ** (width - 1), (1, 0, 0, 1)
            )
    for fn in (ordered_product, ordered_prefix_bank):
        for bad, width, err in (
            (1, 0, ValueError),
            (1, 17, ValueError),
            (100, 2, ValueError),
            (-1, 1, OverflowError),
            (2**64 + 7, 2, OverflowError),
            (1, -1, OverflowError),
            (1, 2**64 + 4, OverflowError),
            (True, 1, TypeError),
            (1, True, TypeError),
        ):
            try:
                fn(bad, width)
            except err:
                pass
            else:
                raise AssertionError((fn.__name__, bad, width))

    import os

    os.environ["NUMBER_COMPILER_ENABLE_CF_CONTINUANT"] = "1"
    from number_compiler.sequences.antihydra.mahler_cf_reciprocal_tile import (
        ReciprocalTile,
    )

    for width in range(17, 33):
        for value in (0, 1, 10 ** (width - 2) + 105, 10**width - 1):
            source = ReciprocalTile(value, (width,), 0, width)
            for begin, end in ((0, width), (1, width), (0, width - 1)):
                digits = str(value).zfill(width)[begin:end]
                assert source.segment(begin, end - begin).entries == _literal_product(
                    digits
                )
    for q in (10002345, 123456789012):
        rows = [str(q * 5**i) for i in range(3)]
        word = "".join(rows)
        tile = ReciprocalTile(q, tuple(map(len, rows)), 0, len(word))
        for begin in range(len(word)):
            for length in range(len(word) - begin + 1):
                assert tile.segment(begin, length).entries == _literal_product(
                    word[begin : begin + length]
                )


if __name__ == "__main__":
    main()

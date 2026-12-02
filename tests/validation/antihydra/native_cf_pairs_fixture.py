"""Isolated native continued-fraction controls."""

from __future__ import annotations


def main() -> None:
    import random
    import struct
    from importlib import import_module

    native = import_module("number_compiler.kernels._cf_continuant")

    if not hasattr(native, "indexed_pair"):
        raise SystemExit(77)
    rng = random.Random(640)

    def product(word: str) -> tuple[int, int, int, int]:
        a, b, c, d = 1, 0, 0, 1
        for digit in word:
            k = int(digit) + 1
            a, b, c, d = a * k + b, a, c * k + d, c
        return a, b, c, d

    # Exercise every base-100 carry-table entry through a complete ordered tile.
    phases = {5 * pow(5, i, 64) // 64: i for i in range(16)}
    assert set(phases) == set(range(5))
    for phase in phases.values():
        for pair in range(100):
            q = (100 + pair) * 1000000 + 15625 * pow(5, phase, 64)
            words = [str(q * 5**i) for i in range(4)]
            got = native.settled_four(q, tuple(map(len, words)), phase)
            assert got == (product("".join(words[:2])), product("".join(words[2:])))
    for phase in range(16):
        suffix = 15625 * pow(5, phase, 64)
        for width in range(7, 17):
            for head in [
                10 ** (width - 7),
                10 ** (width - 6) - 1,
                rng.randrange(10 ** (width - 7), 10 ** (width - 6)),
            ]:
                q = head * 1000000 + suffix
                words = [str(q * 5**i) for i in range(4)]
                widths = tuple(map(len, words))
                if widths[-1] > 18:
                    continue
                assert native.settled_four(q, widths, phase) == (
                    product("".join(words[:2])),
                    product("".join(words[2:])),
                )
                assert native.settled_four(q, widths, (phase + 1) % 16) is None
                assert (
                    native.settled_four(
                        q, (*widths[:2], widths[2] + 1, widths[3]), phase
                    )
                    is None
                )
        for width in range(27, 33):
            for _ in range(25):
                q = (
                    rng.randrange(10 ** (width - 7), 10 ** (width - 6)) * 1000000
                    + suffix
                )
                first = str(q)
                second = str(5 * q)
                w = len(second)
                if not 28 <= w <= 32:
                    continue
                cut = w // 2
                high, low = divmod(q, 10 ** (w - cut))
                a, b, bank = native.indexed_pair(high, low, width, w, phase)
                assert (a, b) == (product(first), product(second))
                for i in range(cut + 1):
                    assert struct.unpack_from("=4Q", bank, 32 * i) == product(
                        second[:i]
                    )
                assert (
                    native.indexed_pair(high, low, width, w, (phase + 1) % 16) is None
                )
                assert native.indexed_pair(high, low + 1, width, w, phase) is None


if __name__ == "__main__":
    main()

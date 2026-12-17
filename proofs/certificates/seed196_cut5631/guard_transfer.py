"""Finite decimal stencil and overlapping triple transfer."""

from collections.abc import Iterator
from functools import cache


def a(d: int, k: int) -> int:
    return (2 * d + int(k >= 5)) % 10


def stencil_cell(left: int, digit: int, right: int) -> int:
    return a(a(digit, left), a(right, digit))


@cache
def H(word: tuple[int, ...]) -> int:
    for _ in range(2):
        word = tuple(
            stencil_cell(c, b, a)
            for a, b, c in zip(word, word[1:], word[2:], strict=False)
        )
    return word[0]


def advance(
    guard: list[set[tuple[int, ...]]], left: bytes
) -> list[set[tuple[int, ...]]]:
    all_digits = tuple(range(10))
    res = []
    maps = []
    n = len(guard)
    for words in guard:
        ext = {}
        for row in words:
            for k, d in enumerate(row):
                ext.setdefault(row[:k], set()).add(d)
        maps.append(ext)
    for j in range(n):
        h = min(3, n - j)
        lo = j - 3
        hi = j + h + 1

        def windows(
            start: int, initial: tuple[int, ...], hi: int = hi, lo: int = lo
        ) -> Iterator[tuple[int, ...]]:
            stack = [(start, initial)]
            while stack:
                i, word = stack.pop()
                if i == hi:
                    yield word
                    continue
                if i < 0:
                    allowed = (left[i],)
                else:
                    last = max(0, lo)
                    allowed = set(all_digits)
                    for s in range(max(last, i - 2), min(i + 1, n)):
                        k = i - s
                        allowed &= (
                            maps[s].get(word[s - lo : s - lo + k], set())
                            if k < min(3, n - s)
                            else allowed
                        )
                for d in allowed:
                    stack.append((i + 1, (*word, d)))

        res.append({tuple(H(w[k : k + 5]) for k in range(h)) for w in windows(lo, ())})
    return res

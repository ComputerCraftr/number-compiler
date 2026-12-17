from collections import deque
from collections.abc import Iterator
from functools import cache

import numpy as np
from guard_transfer import H, a, advance

W = 6020
START = 180000
NS = 2016
B = 576
raw = np.memmap("replay.bin", mode="r", dtype=np.uint8, shape=(NS, 4, 2 + 2 * W))
low = raw[:, :, 2 : 2 + W]
high = raw[:, :, 2 + W :]
T = np.stack([low[:, 0], high[:, 1], low[:, 2], high[:, 3]], axis=1)[:B]
L, R, D = 5626, 5664, 5640
edge = (0, int(high[0, 0, 0]), int(high[0, 0, 1]), int(low[0, 0, 1]), int(low[0, 0, 0]))
Q = deque([edge])
seen = {edge}
while Q:
    p, h0, h1, l1, l0 = Q.popleft()
    b = int(l0 >= 5)
    assert h0 and l0 and b == int(p in (0, 3)), (p, h0, h1, l1, l0)
    for l2 in range(10):
        h = (1, a(l0, l1)) if b else (a(l0, l1), a(l1, l2))
        y = ((p + 1) % 4, *h, a(h1, h0), a(h0, 0))
        if y not in seen:
            seen.add(y)
            Q.append(y)
print("Universal edge graph:", len(seen), "states; seed anchor", edge, flush=True)


@cache
def read(w: tuple[int, ...]) -> tuple[int, ...]:
    h, i, j, k, last = w
    y0, y1, y2 = (a(h, i), a(i, j), a(j, k))
    z0, z1 = (a(y1, y0), a(y2, y1))
    return (j, y1, z0, a(z0, z1))


# Check literal left prefix and all its four phase reads, with zero extension.
A = T[:, 0].astype(np.int16)
P = np.pad(A, ((0, 0), (3, 0)))


def add(d: np.ndarray, k: np.ndarray) -> np.ndarray:
    return (2 * d + (k >= 5)) % 10


u, v, w, x, y = [P[:, i : i + L - 1] for i in range(5)]


def ff(left: np.ndarray, d: np.ndarray, r: np.ndarray) -> np.ndarray:
    return add(add(d, r), add(left, d))


assert np.array_equal(
    ff(ff(u, v, w), ff(v, w, x), ff(w, x, y)), np.roll(A, -1, axis=0)[:, : L - 1]
)
u, v, w, x, y = [P[:, i + 1 : i + 1 + L - 2] for i in range(5)]
y0, y1, y2 = add(u, v), add(v, w), add(w, x)
z0, z1 = add(y1, y0), add(y2, y1)
assert np.array_equal(np.stack([w, y1, z0, add(z0, z1)], axis=1), T[:, :, : L - 2])
anchor = [bytes(r[0]) for r in T]
w = tuple(anchor[0][L:R])
entry = [{w[i : i + 3]} for i in range(R - L)]
for it in range(8):
    G = entry
    for lowrow in anchor:
        G = advance(G, lowrow[L - 3 : L])
    print("guard pass", it, "peak end support", max(map(len, G)), flush=True)
    if all(y <= x for x, y in zip(entry, G, strict=True)):
        break
    entry = [x | y for x, y in zip(entry, G, strict=True)]
else:
    raise RuntimeError("closure failed")
G = entry
for b, lowrow in enumerate(anchor):
    target = anchor[(b + 1) % B]
    assert {H(tuple(lowrow[L - 4 : L]) + w[:1]) for w in G[0]} == {target[L - 1]}, (
        "seam",
        b,
    )
    for j in range(L - 2, D):
        lo, hi = j - L - 2, j - L + 3
        langs = [G[i] for i in range(max(0, lo), min(R - L, hi))]

        def windows(
            start: int,
            initial: tuple[int, ...],
            hi: int = hi,
            lo: int = lo,
            lowrow: bytes = lowrow,
            langs: list[set[tuple[int, ...]]] = langs,
        ) -> Iterator[tuple[int, ...]]:
            stack = [(start, initial)]
            while stack:
                pos, prefix = stack.pop()
                if pos == hi:
                    yield prefix
                    continue
                allowed = {lowrow[L + pos]} if pos < 0 else set(range(10))
                for q in range(max(0, pos - 2, lo), pos + 1):
                    ll = pos - q
                    allowed &= {
                        v[ll]
                        for v in langs[q - max(0, lo)]
                        if ll < len(v) and v[:ll] == prefix[q - lo : pos - lo]
                    }
                for v in allowed:
                    stack.append((pos + 1, (*prefix, v)))

        out = {read(w) for w in windows(lo, ())}
        assert out == {tuple(map(int, T[b, :, j]))}, ("read", b, j, out)
    G = advance(G, lowrow[L - 3 : L])
assert all(y <= x for x, y in zip(entry, G, strict=True))
print(
    "Free exterior guard closed: period divides 576 blocks at all 4 phases through index",
    D - 1,
    flush=True,
)
i = 5630
s = T[:, :, i]
for p in (192, 288, 576, 864):
    pairs = np.argwhere(s != np.roll(s, -p, axis=0))
    assert bool(len(pairs)) == (p != 576)
    b, q = map(int, pairs[0]) if len(pairs) else (0, 0)
    print(
        p,
        "mismatches",
        len(pairs),
        "first sampled witness",
        START + 4 * b + q,
        int(s[b, q]),
        int(s[(b + p) % B, q]),
    )
for p in (192, 288, 576, 864):
    n = int(np.count_nonzero(s[:, 0] != np.roll(s[:, 0], -p)))
    assert bool(n) == (p != 576)
    print("phase-zero", p, "mismatches", n)

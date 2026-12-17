import numpy as np

W = 6020
START = 180000
NS = 2016
raw = np.memmap("replay.bin", mode="r", dtype=np.uint8, shape=(NS, 4, 2 + 2 * W))
low = raw[:, :, 2 : 2 + W]
high = raw[:, :, 2 + W :]
rails = {
    "growth": np.stack([low[:, 0], high[:, 1], low[:, 2], high[:, 3]], axis=1),
    "other": np.stack([high[:, 0], low[:, 1], high[:, 2], low[:, 3]], axis=1),
}
N = NS - 864
for n, a in {**rails, "fixed-low": low, "fixed-high": high}.items():
    print(n)
    for p in [288, 576, 864]:
        m = a[:N] != a[p : p + N]
        mc = (a[:N] >= 5) != (a[p : p + N] >= 5)
        dif = np.any(m, axis=(0, 1))
        first = int(np.argmax(dif)) if dif.any() else W
        z = np.argwhere(m[:, :, 5628:5635])
        wit = []
        if len(z):
            i, b, j = map(int, z[0])
            j += 5628
            wit = [
                START + 4 * i + b,
                START + 4 * (i + p) + b,
                j,
                int(a[i, b, j]),
                int(a[i + p, b, j]),
            ]
        print(
            p,
            "first",
            first,
            "fork_digit",
            int(m[:, :, 5628:5635].sum()),
            "fork_carry",
            int(mc[:, :, 5628:5635].sum()),
            "wit",
            wit,
        )


def transfer(x: np.ndarray, rev: bool) -> np.ndarray:
    left, c, r = x[..., :-2], x[..., 1:-1], x[..., 2:]
    if rev:
        left, r = r, left
    a = (2 * c + (left >= 5)) % 10
    b = (2 * r + (c >= 5)) % 10
    return (2 * a + (b >= 5)) % 10


for n, a in rails.items():
    for rev in [False, True]:
        x = transfer(transfer(a[:50, 0, :100], rev), rev)
        print(
            n, rev, [int((x != a[1:51, 0, s : s + x.shape[1]]).sum()) for s in range(5)]
        )
for p in [288, 576, 864]:
    print(
        "global crt",
        p,
        (raw[:N, :, :2] != raw[p : p + N, :, :2]).sum(axis=(0, 1)).tolist(),
    )
A = rails["growth"]
lo, hi = 5629, 5633
Z = A[:, :, lo:hi]
P = A[:, :, [lo - 1, lo, hi - 1, hi]] >= 5
V = Z @ np.array([1, 10, 100, 1000], dtype=np.int64)
R = np.stack([V % 9, V % 11], axis=-1)
print("annulus zero-based", lo, hi - 1)
for p in (288, 576, 864):
    print(
        "response counts",
        p,
        int(np.any(Z[:N] != Z[p : p + N], axis=-1).sum()),
        int(np.any(P[:N] != P[p : p + N], axis=-1).sum()),
        int(np.any(R[:N] != R[p : p + N], axis=-1).sum()),
        int(
            (
                raw[p : p + N, :, 1] != (raw[:N, :, 1].astype(int) * pow(6, p, 11)) % 11
            ).sum()
        ),
    )
for t in (180839, 181991, 183143, 184295):
    b, k = divmod(t - START, 4)
    print(
        "pointed",
        t,
        "".join(map(str, Z[b, k])),
        P[b, k].astype(int).tolist(),
        R[b, k].tolist(),
    )

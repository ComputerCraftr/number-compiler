"""Euclidean summation of affine rational floors."""


def floor_sum(n: int, m: int, a: int, b: int) -> int:
    """Sum floor((a*i+b)/m) for 0 <= i < n by transposing the lattice."""
    if m <= 0 or n < 0:
        raise ValueError("invalid floor sum domain")
    out = 0
    while True:
        q, a = divmod(a, m)
        out += q * n * (n - 1) // 2
        q, b = divmod(b, m)
        out += q * n
        y = a * n + b
        if y < m:
            return out
        n, b = divmod(y, m)
        m, a = a, m

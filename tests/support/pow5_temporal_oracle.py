"""Independent literal continuant for fixed-cut powers-of-five controls."""


def literal_temporal_band(
    exponent: int, cut: int, width: int, rows: int, modulus: int
) -> tuple[tuple[int, int], tuple[int, int]]:
    a, b, c, d = 1, 0, 0, 1
    for row in range(rows):
        value = pow(5, exponent + row) % 10**cut // 10 ** (cut - width)
        for letter in f"{value:0{width}d}":
            coefficient = int(letter) + 1
            a, b, c, d = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
    return ((a, b), (c, d))

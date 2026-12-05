"""Independent ordered matrix readout for physical hexadecimal test words."""


def literal_hex_matrix(word: str, modulus: int) -> tuple[int, int, int, int]:
    product = (1, 0, 0, 1)
    for symbol in word:
        digit = int(symbol, 16)
        a, b, c, d = product
        product = ((a * digit + b) % modulus, a, (c * digit + d) % modulus, c)
    return product

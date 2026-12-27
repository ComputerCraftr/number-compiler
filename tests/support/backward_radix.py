"""Independent exact proposal for testing the checked backward source."""


def proposal(
    a: int, q: int, radix: int, start: int, count: int
) -> tuple[bytes, int, int, int, int, int, int]:
    inverse = pow(radix, -1, q)
    initial = state = a * pow(inverse, start, q) % q
    digits = bytearray()
    for _ in range(count):
        prior = inverse * state % q
        digits.append((radix * prior - state) // q)
        state = prior
    left, right, euclid = q, radix, 0
    while right:
        left, right = right, left % right
        euclid += 1
    products = start.bit_count() + max(0, start.bit_length() - 1)
    return bytes(digits), initial, state, inverse, euclid, products, count

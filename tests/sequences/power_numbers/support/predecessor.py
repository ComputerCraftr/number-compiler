"""Bounded literal reference for binary predecessor words."""


def literal_predecessor(degree: int, shift: int, level: int) -> int:
    spacing = 1 << level
    numerator = 1 | (1 << (shift * spacing)) | (1 << (degree * spacing))
    divisor = 1 | (1 << shift) | (1 << degree)
    quotient = 0
    while numerator.bit_length() > degree:
        place = numerator.bit_length() - degree - 1
        quotient |= 1 << place
        numerator ^= divisor << place
    assert not numerator
    return quotient

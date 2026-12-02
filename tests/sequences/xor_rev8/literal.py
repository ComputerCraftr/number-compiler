"""Independent integer step for octal XOR reversal controls."""


def xor_oct_step(value: int, multiplier: int) -> int:
    reflected = int(format(value, "o")[::-1], 8)
    if multiplier == 93:
        return (9 * reflected) ^ (3 * reflected)
    return value ^ (multiplier * reflected)

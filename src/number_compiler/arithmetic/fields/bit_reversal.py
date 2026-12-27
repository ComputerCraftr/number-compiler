"""Width-defined packed bit reversal."""

_BYTE_REVERSE = bytes(int(f"{b:08b}"[::-1], 2) for b in range(256))


def reverse_dense_bits(bits: int, width: int) -> int:
    """Reflect a packed Boolean digit plane without visiting decimal columns."""
    if type(width) is not int or width < 0:
        raise ValueError("bit-plane width must be nonnegative")
    if type(bits) is not int or bits < 0 or bits >> width:
        raise ValueError("bit plane exceeds its width")
    if not width:
        return 0
    nbytes = (width + 7) // 8
    return int.from_bytes(
        bits.to_bytes(nbytes, "little").translate(_BYTE_REVERSE), "big"
    ) >> (8 * nbytes - width)

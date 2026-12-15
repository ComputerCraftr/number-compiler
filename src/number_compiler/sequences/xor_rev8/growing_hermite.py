"""Direct signed jets from the guarded six-plane growing Cartier source.

The six binary inlet convolutions must be combined by XOR BEFORE lifting
into the signed Z/16 receiver. Use exact carry-free Kronecker products
with one lane per coefficient; every convolution coefficient is at most
source.width. Only the demanded coefficient slice is retained. Positional
residue masks then contract the two jets without decoding a digit band.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger

if TYPE_CHECKING:
    from .growing_cartier import GrowingCartierSource


_GROWING_HERMITE_CALLS = "xor_rev8_growing_hermite_calls"
_GROWING_HERMITE_PRODUCTS = "xor_rev8_growing_hermite_products"
_GROWING_HERMITE_LANES = "xor_rev8_growing_hermite_lanes"


def _spaced(word: int, count: int, stride: int, *, reverse: bool = False) -> int:
    values = word.to_bytes(count, "little")
    if reverse:
        values = values[::-1]
    if stride == 1:
        return int.from_bytes(values, "little")
    expanded = bytearray(count * stride)
    expanded[::stride] = values
    return int.from_bytes(expanded, "little")


def _repeated_mask(count: int, bits: int) -> int:
    return ((1 << (bits * count)) - 1) // ((1 << bits) - 1)


def growing_hermite(
    source: GrowingCartierSource,
    index: int,
    start: int,
    count: int,
    ledger: ResourceLedger,
    scratch: int,
) -> tuple[int, int]:
    if index < 0 or start < 0 or not 1 <= count <= 4096:
        raise ValueError("invalid growing Cartier Hermite demand")
    active = min(count, max(0, source.width + index - start))
    if not active:
        return 0, 0
    width = source.width
    extent = width + active - 1
    # The largest integer convolution coefficient is width, strictly
    # below 2**bits even at powers of two. No carry crosses a lane.
    stride = (width.bit_length() + 7) // 8
    bits = 8 * stride
    coordinate_bits = index.bit_length() + start.bit_length()
    with LedgerReservation(ledger, scratch) as reservation:
        reservation.reserve(
            nodes=source.band_nodes(count, coordinate_bits)
            + 16 * stride * (extent + width + count)
            + 256
        )
        grouped, kernels = source.receiving_kernels(index, start, active, ledger)
        inlets = {
            word: _spaced(word, width, stride, reverse=True)
            for word in set(word for lanes in grouped for _, word in lanes)
        }
        mask = _repeated_mask(active, bits)
        shift = bits * (width - 1)
        a = b = products = 0
        masks = tuple(
            _repeated_mask((active + 15 - j) // 16, 16 * bits) << (j * bits)
            for j in range(min(16, active))
        )
        for output, lanes in enumerate(grouped):
            plane = 0
            for root, word in lanes:
                kernel = _spaced(kernels[root], extent, stride)
                plane ^= ((kernel * inlets[word]) >> shift) & mask
                products += 1
            for j, selected in enumerate(masks):
                signed = (plane & selected).bit_count() << output
                if j & 1:
                    signed = -signed
                a += signed
                b -= j * signed
        ledger.bump(_GROWING_HERMITE_CALLS)
        ledger.bump(_GROWING_HERMITE_PRODUCTS, products)
        ledger.bump(_GROWING_HERMITE_LANES, active * 3)
        return a & 15, b & 15

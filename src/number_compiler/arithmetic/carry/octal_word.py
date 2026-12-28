"""Validated finite octal word responses from the shared native kernel."""

from collections.abc import Callable
from itertools import islice

OctalWordKernel = Callable[..., tuple[tuple[int, int, int], ...]]
OctalSelectedKernel = Callable[..., tuple[int, int, int]]
OctalWordRow = tuple[tuple[int, ...], int, int]
_PackedRow = tuple[int, int, int]


def octal_scalar_step(
    source: int, reflected: int, multiplier: int, inlet: int
) -> tuple[int, int]:
    """Advance one caller-validated ordered octal XOR carry cell."""
    carry, digit = divmod(multiplier * reflected + inlet, 8)
    return carry, source ^ digit


def octal_period_fixed_carries(
    reflected: list[int], start: int, multiplier: int, max_state_bits: int
) -> tuple[int, ...] | None:
    """Close a checked periodic carry word without replaying each inlet.

    The caller owns the ordered octal source and has already charged the
    ordinary per-inlet work. Return None if packing is not funded.
    """
    if (
        type(reflected) is not list
        or type(start) is not int
        or not 0 <= start < len(reflected)
        or type(multiplier) is not int
        or multiplier not in (2, 3)
        or type(max_state_bits) is not int
        or max_state_bits < 1
    ):
        raise ValueError("invalid periodic octal carry source")
    period = len(reflected) - start
    shift = 3 * period
    if shift + multiplier.bit_length() > max_state_bits:
        return None
    # For d[0..n), repeated floor((m*d+c)/8) in reverse order equals
    # floor((m*base8(d)+c)/8**n). Preflight bounds the product and inlets.
    digits = bytes(islice(reflected, start, None))
    if max(digits) > 7:
        raise ValueError("invalid periodic octal carry digit")
    packed = int(bytes(48 + digit for digit in digits), 8)
    weighted = multiplier * packed
    return tuple(
        inlet for inlet in range(multiplier) if (weighted + inlet) >> shift == inlet
    )


def _pack_sources(
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
) -> tuple[int, int, int, int]:
    """Validate and pack one bounded pair of octal source words."""
    width = len(source)
    if not 1 <= width <= 20 or len(reflected) != width or mode not in (2, 3, 93):
        raise ValueError("invalid native octal interval")
    if any(
        type(digit) is not int or not 0 <= digit < 8 for digit in source + reflected
    ):
        raise ValueError("invalid native octal digit")
    x = sum(digit << (3 * i) for i, digit in enumerate(source))
    y = sum(digit << (3 * i) for i, digit in enumerate(reflected))
    states = 27 if mode == 93 else mode
    return x, y, width, states


def _check_row(row: _PackedRow, width: int, states: int) -> None:
    digits, outlet, extent = row
    if (
        type(digits) is not int
        or type(outlet) is not int
        or type(extent) is not int
        or not 0 <= digits < 1 << (3 * width)
        or not 0 <= outlet < states
        or extent != (digits.bit_length() + 2) // 3
    ):
        raise RuntimeError("invalid native octal action row")


def _checked_packed_rows(
    kernel: OctalWordKernel,
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
) -> tuple[_PackedRow, ...]:
    """Pack the source and validate every untrusted native carry row."""
    x, y, width, states = _pack_sources(source, reflected, mode)
    raw = kernel(x, y, width, mode)
    if len(raw) != states:
        raise RuntimeError("invalid native octal action receipt")
    for row in raw:
        _check_row(row, width, states)
    return raw


def _decode_row(row: _PackedRow, width: int) -> OctalWordRow:
    digits, outlet, extent = row
    return tuple((digits >> (3 * i)) & 7 for i in range(width)), outlet, extent


def octal_word_response(
    kernel: OctalWordKernel,
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
) -> tuple[OctalWordRow, ...]:
    """Pack one ordered word and validate and decode every carry response."""
    rows = _checked_packed_rows(kernel, source, reflected, mode)
    return tuple(_decode_row(row, len(source)) for row in rows)


def octal_word_selected_response(
    kernel: OctalWordKernel,
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
    inlet: int,
) -> OctalWordRow:
    """Validate all native rows and decode only the already selected inlet."""
    states = 27 if mode == 93 else mode
    if type(inlet) is not int or not 0 <= inlet < states:
        raise ValueError("invalid native octal inlet")
    rows = _checked_packed_rows(kernel, source, reflected, mode)
    return _decode_row(rows[inlet], len(source))


def octal_word_single_native_response(
    kernel: OctalSelectedKernel,
    source: tuple[int, ...],
    reflected: tuple[int, ...],
    mode: int,
    inlet: int,
) -> OctalWordRow:
    """Check one native product for an inlet proposed by the caller."""
    if mode not in (2, 3) or type(inlet) is not int or not 0 <= inlet < mode:
        raise ValueError("invalid selected native octal inlet")
    x, y, width, states = _pack_sources(source, reflected, mode)
    row = kernel(x, y, width, mode, inlet)
    _check_row(row, width, states)
    return _decode_row(row, width)

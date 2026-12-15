"""Ordered three-digit transitions from the physical parent of a power of five."""

from array import array
from os import environ

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    append_decimal_digits,
    append_decimal_value,
)
from number_compiler.kernels import native_continuant_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)

_ONE: MatrixEntries = (1, 0, 0, 1)
_PAYLOAD = 1000 * 10 + 1366 * 2


def _join(left: MatrixEntries, right: MatrixEntries, mod: int) -> MatrixEntries:
    a, b, c, d = left
    e, f, g, h = right
    return (
        (a * e + b * g) % mod,
        (a * f + b * h) % mod,
        (c * e + d * g) % mod,
        (c * f + d * h) % mod,
    )


def _portable(rows: int, modulus: int, cap: int) -> tuple[int, ...] | None:
    if cap < 2366:
        return None
    table = array("H", [0]) * 5000
    word = array("H", [0]) * 1366
    word[0] = 1
    length = 1
    cost = 2366
    tiles = misses = edges = 0
    total = _ONE
    for _ in range(rows):
        acc = _ONE
        carry = 0
        for j in range(length - 1):
            cost += 2
            if cost > cap:
                return None
            high, low = divmod(word[j], 200)
            pos = 5 * (low + 200 * carry)
            if not table[pos + 1]:
                cost += 3
                if cost > cap:
                    return None
                misses += 1
                child = 5 * low + carry
                table[pos] = child
                table[pos + 1 : pos + 5] = array(
                    "H", append_decimal_value(child, 100, _ONE)
                )
            word[j] = table[pos]
            carry = high
            acc = _join(
                (table[pos + 1], table[pos + 2], table[pos + 3], table[pos + 4]),
                acc,
                modulus,
            )
            tiles += 1
        top = 5 * word[length - 1] + carry
        width = 1 + (top >= 10) + (top >= 100) + (top >= 1000)
        cost += width + 2
        if cost > cap:
            return None
        edges += width
        word[length - 1] = top % 1000
        if top >= 1000:
            word[length] = top // 1000
            length += 1
        acc = _join(append_decimal_value(top, 10 ** (width - 1), _ONE), acc, modulus)
        total = _join(total, acc, modulus)
    return (*total, tiles, misses, edges, length, 0)


def _ordered_parent_tiles(
    rows: int, modulus: int, ledger: ResourceLedger, cap: int
) -> dict[str, object]:
    """Start at one. Low blocks supply the carry, high blocks act on the left."""
    leaf = getattr(native_continuant_module(), "complete_tiles", None)
    native = callable(leaf)
    owner = ledger.register("cf-parent-tiles", "observer-scratch")
    with ledger.reservation(owner, nodes=256 + (_PAYLOAD + 7) // 8):
        packet: object = (
            leaf(
                rows,
                modulus,
                cap,
                environ.get("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO") == "1",
            )
            if callable(leaf)
            else _portable(rows, modulus, cap)
        )
        if packet is None:
            raise BlockContextBudgetExceeded(
                "complete product exceeds tile work budget"
            )
        if not is_exact_integer_tuple(packet) or len(packet) != 9:
            raise ArithmeticError("invalid ordered tile packet")
        matrix = packet[:4]
        tiles, misses, edges, length, batches = packet[4:]
        work = 2366 + 2 * tiles + 3 * misses + edges + 2 * rows
        digits = 3 * tiles + edges
        a, b, c, d = matrix
        if (
            not 0 <= misses <= min(1000, tiles)
            or not rows <= edges <= 4 * rows
            or not 1 <= length <= (rows + 2) // 3
            or not 0 <= tiles <= rows * (length - 1)
            or not 0 <= batches <= tiles // 16
            or work > cap
            or any(not 0 <= i < modulus for i in matrix)
            or (a * d - b * c - (-1) ** (digits % 2)) % modulus
        ):
            raise ArithmeticError("foreign ordered tile receipt")
        return {
            "rows": rows,
            "modulus": modulus,
            "matrix": matrix,
            "coefficient_count": digits,
            "source_rows": rows,
            "terminal_dispatches": 0,
            "scope": "ordered physical parent tiles",
            "work": {
                "native": native,
                "tile_lookups": tiles,
                "tile_hits": tiles - misses,
                "compiled_tiles": misses,
                "leaf_digits": 3 * misses + edges,
                "leading_digits": edges,
                "matrix_joins": tiles + 2 * rows,
                "coefficient_work": work,
                "peak_frontier_words": length,
                "workspace_payload_bytes": _PAYLOAD + 32 * native,
                "avx2_key_batches": batches,
            },
        }


def complete_ordered_product(
    rows: int,
    modulus: int,
    *,
    ledger: ResourceLedger,
    max_observer_terms: int = 1_000_000,
) -> dict[str, object]:
    """Multiply complete rows 5^1 through 5^rows, in physical order.

    Full input rows start at 5^1. Wide products carry the exact base-1000
    frontier forward. They still visit each chronological row.
    """
    require_integer(rows, "complete rows", 0, 4096)
    require_integer(modulus, "matrix modulus", 2, 25)
    if modulus not in (5, 25):
        raise ValueError("complete product requires modulus 5 or 25")
    require_integer(max_observer_terms, "observer work", 0, 1_000_000)
    if type(ledger) is not ResourceLedger:
        raise TypeError("complete product requires a resource ledger")
    # 5^3 > 10^2, so this is a rigorous lower bound for source digits.
    lower = sum(1 + (2 * n) // 3 for n in range(1, rows + 1))
    if rows >= 256:
        # The open top has at most four digits. Each three-digit interior
        # requires one parent lookup and one ordered matrix composition.
        if 2366 + 2 * max(0, lower - 4 * rows) // 3 > max_observer_terms:
            raise BlockContextBudgetExceeded(
                "complete product exceeds tile work budget"
            )
        return _ordered_parent_tiles(rows, modulus, ledger, max_observer_terms)
    if lower > max_observer_terms:
        raise BlockContextBudgetExceeded("complete product exceeds digit work budget")
    matrix: MatrixEntries = (1, 0, 0, 1)
    digits = 0
    # Each entry grows by at most a factor of 11 per digit. Keep one
    # bounded row and both sets of four entries live during the fold.
    owner = ledger.register("cf-complete-product", "observer-scratch")
    with (
        ledger.reservation(owner, nodes=128 + rows + 8 * ((4 * rows + 69) // 64)),
        Pow5OrderedBlockSource(ledger, reciprocal=True, shared_cache=False) as source,
    ):
        for exponent in range(1, rows + 1):
            word = source.row_digits(exponent, max_bits=3 * exponent)
            if digits + len(word) > max_observer_terms:
                raise BlockContextBudgetExceeded(
                    "complete product exceeds digit work budget"
                )
            a, b, c, d = append_decimal_digits((x - 48 for x in word), matrix)
            matrix = (a % modulus, b % modulus, c % modulus, d % modulus)
            digits += len(word)
    return {
        "rows": rows,
        "modulus": modulus,
        "matrix": matrix,
        "coefficient_count": digits,
        "source_rows": rows,
        "terminal_dispatches": rows,
        "scope": "bounded exact ordered physical source rows",
    }

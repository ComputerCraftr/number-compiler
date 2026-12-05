"""First mismatch of a binary source against -1/3, and its receiving band.

Words are complete LSD-first nonnegative binary SLPs. REPEAT is a spatial
word constructor; no temporal occurrence or parity itinerary is stored.
The first mismatch is a demanded spatial address, not a semantic time ID.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp import SLPArena, SLPNode
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.branch_quotients import PRIME_BANK
from number_compiler.arithmetic.fields.inverse_three_clock import (
    validate_clock_precision,
)

MAX_SPATIAL_NODES = 65536
MAX_ADDRESS_BITS = 16384


@dataclass(frozen=True, slots=True)
class _Band:
    length: int
    low: int
    residues: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class _Alternating:
    band: _Band
    first: int
    mismatch: int | None
    tail: _Band | None


@dataclass(frozen=True, slots=True)
class AlternatingReturnProjection:
    """A spatial demand result on a complete odd source, not an action ID."""

    exponent: int
    precision: int
    source_low: int
    unit: int
    primes: tuple[int, ...]
    source_residues: tuple[int, ...]
    unit_residues: tuple[int, ...]
    grammar_nodes: int
    interval_visits: int


def project_alternating_return(
    arena: SLPArena,
    root: int,
    precision: int,
    *,
    primes: tuple[int, ...] = (),
    reserve_bits: Callable[[int], None],
    max_nodes: int = MAX_SPATIAL_NODES,
) -> AlternatingReturnProjection:
    """Issue q=v2(3*A+1) and V=(3*A+1)/2**q at requested receiving precision.

    No source-width product, modulus 2**q, output row, or repeated-copy
    traversal. Each distinct source node is folded once. Each repeat uses a
    closed geometric response, including noninvertible 2**length-1 mod p.
    The source grammar is supplied, not claimed constructible for every seed.
    """
    validate_clock_precision(precision)
    if (
        type(arena) not in (SLPArena, LedgerSLPArena)
        or type(root) is not int
        or not 0 <= root < len(arena.nodes)
        or precision < 1
        or type(primes) is not tuple
        or len(set(primes)) != len(primes)
        or any(type(p) is not int or p not in PRIME_BANK for p in primes)
        or not callable(reserve_bits)
        or type(max_nodes) is not int
        or not 1 <= max_nodes <= MAX_SPATIAL_NODES
    ):
        raise ValueError("invalid spatial odd-return demand")
    arena.empty()  # closed ledgered arenas refuse
    if arena.node_storage_poisoned:
        raise ValueError("stale spatial source grammar")
    root_node = arena.nodes[root]
    generation = arena.node_id_generation
    if (
        type(root_node) is not SLPNode
        or type(root_node.length) is not int
        or root_node.length < 1
    ):
        raise ValueError("nonempty binary source required")
    address_bits = root_node.length.bit_length()
    if address_bits > MAX_ADDRESS_BITS:
        raise BlockContextBudgetExceeded("spatial source address exceeds budget")
    record_bits = 32 * (address_bits + precision + 32 * len(primes) + 256)
    reserve_bits(8 * record_bits)
    mask = (1 << precision) - 1
    empty = _Band(0, 0, (0,) * len(primes))
    identity = _Alternating(empty, 0, None, None)
    reduced = pending = highwater = 0

    def reserve() -> None:
        nonlocal highwater
        need = reduced + pending + 8
        if need > highwater:
            highwater = 1 << (need - 1).bit_length()
            reserve_bits(highwater * record_bits)

    def schedule(n: int) -> None:
        nonlocal pending
        pending += n
        reserve()

    def unschedule(n: int) -> None:
        nonlocal pending
        pending -= n

    def evaluate(_: int) -> None:
        nonlocal reduced
        reduced += 1
        if reduced > max_nodes:
            raise BlockContextBudgetExceeded(
                "spatial source grammar exceeds node budget"
            )
        reserve()

    def validate(node: SLPNode) -> None:
        if (
            type(node) is not SLPNode
            or any(
                type(v) is not int
                for v in (
                    node.id,
                    node.length,
                    node.symbol,
                    node.left,
                    node.right,
                    node.child,
                    node.count,
                )
            )
            or not 0 <= node.id < len(arena.nodes)
            or arena.nodes[node.id] is not node
            or not 0 <= node.length <= root_node.length
            or node.length.bit_length() > MAX_ADDRESS_BITS
        ):
            raise ValueError("malformed spatial grammar node")
        if node.kind == "EMPTY":
            valid = node.length == 0
        elif node.kind == "TERM":
            valid = node.length == 1 and node.symbol in (0, 1)
        elif node.kind == "CONCAT":
            valid = (
                0 <= node.left < node.id
                and 0 <= node.right < node.id
                and node.length
                == arena.nodes[node.left].length + arena.nodes[node.right].length
            )
        elif node.kind == "REPEAT":
            valid = (
                0 <= node.child < node.id
                and node.count > 0
                and node.count.bit_length() <= MAX_ADDRESS_BITS
                and arena.nodes[node.child].length > 0
                and node.length == arena.nodes[node.child].length * node.count
            )
        else:
            valid = False
        if not valid:
            raise ValueError("invalid spatial binary grammar law")

    def join_band(a: _Band, b: _Band) -> _Band:
        if not a.length:
            return b
        if not b.length:
            return a
        low = a.low if a.length >= precision else (a.low + (b.low << a.length)) & mask
        residues = tuple(
            (x + pow(2, a.length % (p - 1), p) * y) % p
            for p, x, y in zip(primes, a.residues, b.residues, strict=True)
        )
        return _Band(a.length + b.length, low, residues)

    def repeat_band(a: _Band, count: int) -> _Band:
        if not count or not a.length:
            return empty
        if count == 1:
            return a
        low = a.low
        if a.length < precision:
            # Only enough copies to reach the FIXED binary receiving cut.
            # The geometric closed form uses at most precision+length bits.
            copies = min(count, (precision + a.length - 1) // a.length)
            g = ((1 << (a.length * copies)) - 1) // ((1 << a.length) - 1)
            low = low * g & mask
        residues: list[int] = []
        for p, x in zip(primes, a.residues, strict=True):
            step = pow(2, a.length % (p - 1), p)
            g = (
                count % p
                if step == 1
                else (pow(step, count % (p - 1), p) - 1) * pow(step - 1, -1, p) % p
            )
            residues.append(x * g % p)
        return _Band(a.length * count, low, tuple(residues))

    def atom(digit: int) -> _Alternating:
        if type(digit) is not int or digit not in (0, 1):
            raise ValueError("nonbinary spatial source")
        return _Alternating(_Band(1, digit, (digit,) * len(primes)), digit, None, None)

    def join(a: _Alternating, b: _Alternating) -> _Alternating:
        length = a.band.length
        if not length:
            return b
        if not b.band.length:
            return a
        hit, tail = a.mismatch, a.tail
        if hit is not None:
            assert tail is not None
            tail = join_band(tail, b.band)
        elif b.first != (a.first ^ (length & 1)):
            hit, tail = length, b.band
        elif b.mismatch is not None:
            hit, tail = length + b.mismatch, b.tail
        return _Alternating(join_band(a.band, b.band), a.first, hit, tail)

    def repeat(a: _Alternating, count: int) -> _Alternating:
        if not count or not a.band.length:
            return identity
        if count == 1:
            return a
        hit, tail = a.mismatch, a.tail
        if hit is not None:
            assert tail is not None
            tail = join_band(tail, repeat_band(a.band, count - 1))
        elif a.band.length & 1:
            hit, tail = a.band.length, repeat_band(a.band, count - 1)
        return _Alternating(repeat_band(a.band, count), a.first, hit, tail)

    table = fold_slp_dag(
        arena,
        root,
        empty_value=identity,
        terminal_value=atom,
        concatenate=join,
        repeat=repeat,
        on_schedule=schedule,
        on_unschedule=unschedule,
        on_pending=validate,
        on_evaluate=evaluate,
    )
    total = table[root]
    if total.band.length != root_node.length or total.first != 1:
        raise ValueError("complete positive odd centered source required")
    q = total.mismatch
    if q is None:
        # Beyond the supplied most-significant bit, an integer has zeros.
        q = total.band.length + (total.band.length & 1)
    if q < 1:
        raise ArithmeticError("odd source lost its initial parity")
    # The first mismatch in the two-state alternation is exactly v2(3*A+1).
    # The normalized unit is 3*the upper word plus carry 1 (even q) or 2.
    # The suffix at the first mismatch is itself a composable band
    # response, not a deferred interval lookup or a constructed output word.
    suffix = total.tail if total.tail is not None else empty
    carry = 1 + (q & 1)
    unit = (3 * suffix.low + carry) & mask
    if not unit & 1:
        raise ArithmeticError("spatial normalization lost the exact valuation")
    if (
        arena.node_storage_poisoned
        or arena.node_id_generation != generation
        or root >= len(arena.nodes)
        or arena.nodes[root] is not root_node
    ):
        raise ValueError("spatial source changed during projection")
    return AlternatingReturnProjection(
        q,
        precision,
        total.band.low,
        unit,
        primes,
        total.band.residues,
        tuple(
            (3 * v + carry) % p for p, v in zip(primes, suffix.residues, strict=True)
        ),
        reduced,
        0,
    )

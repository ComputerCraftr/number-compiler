"""Immutable decimal index grammar and exact composable carry pullback.

The grammar describes a query coordinate, not a proof of survival.  Only the
admitted weighted source locator binds it to a physical Entry/Near action.
Source nodes are copied once; neither the index nor a skipped digit word is
materialized.  Long blocks are represented by a base carry and a threshold.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.slp import SLPArena, SLPNode
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import (
    LedgerReservation,
    OwnedMemo,
    ResourceLedger,
)
from number_compiler.resources.metric_keys import comma as keys
from number_compiler.sequences.comma.entry_decimal import floor_decimal_scale
from number_compiler.sequences.comma.weighted_index_locator import (
    LocatedEntry,
    RationalOrigin,
)

if TYPE_CHECKING:
    from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
    from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
    from number_compiler.sequences.comma.source_sector_candidate import SignedSourceCut

Charge = Callable[[int], None]


def _words(*values: int) -> int:
    return sum(max(1, (abs(v).bit_length() + 63) // 64) for v in values)


@dataclass(frozen=True, slots=True)
class DigitNode:
    kind: str
    length: int
    symbol: int = -1
    left: int = -1
    right: int = -1
    child: int = -1
    count: int = 0


@dataclass(frozen=True, slots=True)
class CarryMap:
    """Guarded exact carry, either a short affine floor or a long threshold."""

    width: int
    numerator: int | None = None
    radix: int = 1
    base: int = 0
    threshold: int | None = None

    def at(self, inlet: int, guard: int) -> int:
        if not -guard <= inlet <= guard:
            raise ArithmeticError("decimal carry inlet is outside its invariant")
        out = (
            (self.numerator + inlet) // self.radix
            if self.numerator is not None
            else self.base + int(self.threshold is not None and inlet >= self.threshold)
        )
        if not -guard <= out <= guard:
            raise ArithmeticError("decimal carry image is outside its invariant")
        return out

    def first_ge(self, target: int, guard: int) -> int:
        if target > self.at(guard, guard):
            return guard + 1
        if target <= self.at(-guard, guard):
            return -guard
        if self.numerator is not None:
            return self.radix * target - self.numerator
        if self.threshold is None:
            raise ArithmeticError("constant carry has no interior threshold")
        return self.threshold


class GrammarIndexQuery:
    """A positive LSD-first index, owned by a query's resource ledger."""

    def __init__(
        self,
        arena: SLPArena,
        root: int,
        ledger: ResourceLedger,
        work: Charge,
        bits: Charge,
    ) -> None:
        root = require_integer(root, "decimal index grammar root", 0)
        if arena.node_storage_poisoned or root >= len(arena.nodes):
            raise ValueError("decimal index grammar is not coherent")
        generation = arena.node_id_generation
        self.ledger, self.work, self.bits = ledger, work, bits
        self._reservation = LedgerReservation(
            ledger, ledger.register("comma-index-grammar", "comma_query_artifact")
        )
        self._maps: OwnedMemo[int, CarryMap] | None = None
        self._coefficient: int | None = None
        self._coefficient_words = 0
        self._scratch = ledger.register(
            "comma-index-grammar-scratch", "observer-scratch"
        )
        self._closed = False
        try:
            # Snapshot only reachable canonical nodes, validating every edge.
            copied: dict[int, int] = {}
            rows: list[DigitNode] = []
            nonzero: list[int] = []
            stack = [(root, False)]
            while stack:
                idx, finish = stack.pop()
                if idx in copied:
                    continue
                if not 0 <= idx < len(arena.nodes):
                    raise ValueError("foreign decimal grammar child")
                node = arena.nodes[idx]
                if type(node) is not SLPNode or node.id != idx or node.length < 0:
                    raise ValueError("invalid decimal grammar node")
                children = (
                    (node.left, node.right)
                    if node.kind == "CONCAT"
                    else (node.child,)
                    if node.kind == "REPEAT"
                    else ()
                )
                if any(not 0 <= v < idx for v in children):
                    raise ValueError("decimal grammar edge is not topological")
                if not finish and children:
                    stack.append((idx, True))
                    stack.extend(
                        (v, False) for v in reversed(children) if v not in copied
                    )
                    continue
                work(1)
                self._reservation.reserve(
                    nodes=10 + _words(node.length, node.count), entries=1
                )
                if node.kind == "EMPTY" and node.length == 0:
                    row = DigitNode("EMPTY", 0)
                    nz = 0
                elif node.kind == "TERM" and node.length == 1 and 0 <= node.symbol <= 9:
                    row = DigitNode("TERM", 1, node.symbol)
                    nz = int(node.symbol != 0)
                elif node.kind == "CONCAT":
                    left, right = (copied[v] for v in children)
                    if (
                        node.length != rows[left].length + rows[right].length
                        or not rows[left].length
                        or not rows[right].length
                    ):
                        raise ValueError(
                            "decimal grammar concatenation has wrong length"
                        )
                    row = DigitNode("CONCAT", node.length, left=left, right=right)
                    nz = (
                        rows[left].length + nonzero[right]
                        if nonzero[right]
                        else nonzero[left]
                    )
                elif node.kind == "REPEAT":
                    c = copied[node.child]
                    if (
                        node.count < 2
                        or rows[c].length <= 0
                        or node.length != rows[c].length * node.count
                    ):
                        raise ValueError("decimal grammar repeat has wrong length")
                    row = DigitNode("REPEAT", node.length, child=c, count=node.count)
                    nz = (
                        (node.count - 1) * rows[c].length + nonzero[c]
                        if nonzero[c]
                        else 0
                    )
                else:
                    raise ValueError("decimal index grammar has a nondecimal node")
                copied[idx] = len(rows)
                rows.append(row)
                nonzero.append(nz)
            if arena.node_storage_poisoned or arena.node_id_generation != generation:
                raise PermissionError("decimal index grammar changed during binding")
            self.nodes = tuple(rows)
            self.root = copied[root]
            self._length = nonzero[self.root]
            if not self._length:
                raise ValueError("A367620 index must be positive")
            self._seal = (id(self.nodes), self.root, self._length)
            self._maps = OwnedMemo(
                ledger,
                ledger.register("comma-index-carry-maps", "query_memo"),
                node_cost=lambda k, v: (
                    8
                    + _words(
                        k, v.width, v.numerator or 0, v.radix, v.base, v.threshold or 0
                    )
                ),
            )
            ledger.bump(keys.COMMA_INDEX_GRAMMAR_NODES, len(rows))
        except BaseException:
            self.close()
            raise

    @property
    def length(self) -> int:
        self.require_active()
        return self._length

    def require_active(self) -> None:
        if self._closed or self._seal != (id(self.nodes), self.root, self._length):
            raise PermissionError("decimal index grammar lost its owner binding")

    def source_binding(self) -> tuple[int, int, int]:
        """Return the checked source coordinates used by issued cuts."""
        self.require_active()
        return self._seal

    def _chunks(self, start: int, count: int) -> Iterator[tuple[int, int]]:
        """Ordered full-node powers covering the cut (node -1 is zero)."""
        available = max(0, min(count, self._length - start))
        stack: list[tuple[int, int, int, bool]] = []
        if count > available:
            stack.append((-1, 0, count - available, True))
        if available:
            stack.append((self.root, start, available, False))
        while stack:
            node, offset, width, power = stack.pop()
            self.work(1)
            if not width:
                continue
            if power:
                yield node, width
                continue
            row = self.nodes[node]
            if offset == 0 and width == row.length:
                yield node, 1
            elif row.kind == "CONCAT":
                left = self.nodes[row.left].length
                if offset >= left:
                    stack.append((row.right, offset - left, width, False))
                else:
                    low = min(width, left - offset)
                    if width > low:
                        stack.append((row.right, 0, width - low, False))
                    stack.append((row.left, offset, low, False))
            elif row.kind == "REPEAT":
                span = self.nodes[row.child].length
                off = offset % span
                low = min(width, span - off) if off else 0
                q, r = divmod(width - low, span)
                if r:
                    stack.append((row.child, 0, r, False))
                if q:
                    stack.append((row.child, 0, q, True))
                if low:
                    stack.append((row.child, off, low, False))
            else:
                raise ArithmeticError("decimal grammar cut has wrong extent")

    def band(self, start: int, count: int) -> int:
        """Materialize only a bounded demanded word, not a lower prefix."""
        self.require_active()
        require_integer(start, "index digit cut", 0)
        require_integer(count, "index band width", 0)
        if not count:
            return 0
        self.work(1)
        self.bits(4 * count + start.bit_length())
        # The callers demand either an output word or a word bounded by the
        # fixed coefficient/collar bit size. Reserve that workspace first.
        with self.ledger.reservation(
            self._scratch, nodes=16 + 4 * ((4 * count + 63) // 64)
        ):
            return self._band(start, count)

    def _band(self, start: int, count: int) -> int:
        # A range's full nodes each have length <= count, even if the source
        # itself is astronomical. Local memo stores only these bounded words.
        memo: dict[int, int] = {}
        with LedgerReservation(self.ledger, self._scratch) as reservation:

            def value(node: int) -> int:
                stack = [(node, False)]
                while stack:
                    idx, finish = stack.pop()
                    if idx in memo:
                        continue
                    row = self.nodes[idx]
                    deps = (
                        (row.left, row.right)
                        if row.kind == "CONCAT"
                        else (row.child,)
                        if row.kind == "REPEAT"
                        else ()
                    )
                    if deps and not finish:
                        stack.append((idx, True))
                        stack.extend(
                            (d, False) for d in reversed(deps) if d not in memo
                        )
                        continue
                    if row.length > count:
                        raise ArithmeticError("requested band opened a wider source")
                    self.work(1)
                    reservation.reserve(nodes=2 + ((4 * row.length + 63) // 64))
                    if row.kind == "TERM":
                        v = row.symbol
                    elif row.kind == "EMPTY":
                        v = 0
                    elif row.kind == "CONCAT":
                        v = (
                            memo[row.left]
                            + 10 ** self.nodes[row.left].length * memo[row.right]
                        )
                    else:
                        base = 10 ** self.nodes[row.child].length
                        v = memo[row.child] * (10**row.length - 1) // (base - 1)
                    memo[idx] = v
                return memo[node]

            total = 0
            width = 0
            for node, repeats in self._chunks(start, count):
                if node < 0:
                    width += repeats
                    continue
                span = self.nodes[node].length
                v = value(node)
                if repeats > 1 and v:
                    v *= (10 ** (span * repeats) - 1) // (10**span - 1)
                if v:
                    total += v * 10**width
                width += span * repeats
            if width != count:
                raise ArithmeticError("index band does not cover its request")
            return total

    @staticmethod
    def _guard(m: int) -> int:
        return abs(m) + 1

    @staticmethod
    def _cap(guard: int) -> int:
        return (2 * guard).bit_length() // 3 + 1

    def _join(self, low: CarryMap, high: CarryMap, guard: int) -> CarryMap:
        self.work(1)
        self.ledger.bump(keys.COMMA_INDEX_CARRY_JOINS)
        width = low.width + high.width
        if width <= self._cap(guard):
            if low.numerator is None or high.numerator is None:
                raise ArithmeticError("short carry lost its affine form")
            return CarryMap(
                width,
                low.numerator + low.radix * high.numerator,
                low.radix * high.radix,
            )
        base = high.at(low.at(-guard, guard), guard)
        upper = high.at(low.at(guard, guard), guard)
        if upper - base not in (0, 1):
            raise ArithmeticError("long carry has more than two image values")
        threshold = (
            None
            if upper == base
            else low.first_ge(high.first_ge(base + 1, guard), guard)
        )
        return CarryMap(width, base=base, threshold=threshold)

    def _power(self, f: CarryMap, n: int, guard: int) -> CarryMap:
        if not n:
            return CarryMap(0, 0)
        if n == 1:
            return f

        def small(k: int) -> CarryMap:
            result = CarryMap(0, 0)
            base = f
            while k:
                if k & 1:
                    result = self._join(result, base, guard)
                k >>= 1
                if k:
                    base = self._join(base, base, guard)
            return result

        group = self._cap(guard) // f.width + 1
        if n < group:
            return small(n)
        q, r = divmod(n, group)
        long = small(group)
        stable = self._join(long, long, guard) if q > 1 else long
        if stable.numerator is not None:
            raise ArithmeticError("repeat carry did not reach its threshold form")
        if q > 2:
            self.ledger.bump(keys.COMMA_INDEX_CARRY_REPEAT_COLLAPSES)
        # Monotone map on an interval, with a two-adjacent-value image:
        # F^2=F^3, so all complete groups have this same carry response.
        result = CarryMap(
            q * group * f.width, base=stable.base, threshold=stable.threshold
        )
        return self._join(result, small(r), guard) if r else result

    @staticmethod
    def _children(row: DigitNode) -> tuple[int, ...]:
        if row.kind == "CONCAT":
            return row.left, row.right
        if row.kind == "REPEAT":
            return (row.child,)
        return ()

    def _fill_maps(
        self,
        node: int,
        m: int,
        memo: OwnedMemo[int, CarryMap],
        guard: int,
        references: dict[int, int] | None = None,
    ) -> CarryMap:
        stack = [(node, False)]
        while stack:
            idx, finish = stack.pop()
            if memo.get(idx) is not None:
                continue
            row = self.nodes[idx]
            deps = self._children(row)
            if deps and not finish:
                stack.append((idx, True))
                stack.extend((d, False) for d in reversed(deps) if memo.get(d) is None)
                continue
            self.work(1)
            self.ledger.bump(keys.COMMA_INDEX_CARRY_SUMMARIES)
            if row.kind == "TERM":
                result = CarryMap(1, m * row.symbol, 10)
            elif row.kind == "EMPTY":
                result = CarryMap(0, 0)
            elif row.kind == "CONCAT":
                result = self._join(memo[row.left], memo[row.right], guard)
            else:
                result = self._power(memo[row.child], row.count, guard)
            memo[idx] = result
            if references is not None:
                for child in deps:
                    references[child] -= 1
                    if references[child] == 0:
                        del memo[child]
        return memo[node]

    def _full(self, node: int, m: int) -> CarryMap:
        if self._maps is None:
            raise PermissionError("index carry cache is closed")
        memo = self._maps
        guard = self._guard(m)
        # A query compares with one denominator, then reads with a single
        # signed multiplier. Retain one coefficient family, not their product.
        if self._coefficient != m:
            memo.clear()
            if self._coefficient_words:
                self._reservation.release(nodes=self._coefficient_words)
                self._coefficient_words = 0
            words = _words(m)
            self._reservation.reserve(nodes=words)
            self._coefficient_words = words
            self._coefficient = m
        cached = memo.get(node)
        if cached is not None:
            return cached
        try:
            return self._fill_maps(node, m, memo, guard)
        except BlockContextBudgetExceeded:
            # The original reservation failure left no partial entry.  Release
            # cached child summaries and retry with bounded live references.
            memo.clear()
            self.ledger.bump(keys.COMMA_INDEX_CARRY_BOUNDED_RETRIES)
        except BaseException:
            memo.clear()
            raise
        # A completed requested root remains reusable.  Unrequested children
        # are temporary, so release them as soon as their last parent is built.
        with LedgerReservation(self.ledger, self._scratch) as workspace:
            references: dict[int, int] = {}
            expanded: set[int] = set()
            pending = [node]
            while pending:
                idx = pending.pop()
                if idx in expanded:
                    continue
                # Reference counts, visitation state and both explicit stacks
                # are bounded by the reachable nodes and their two edges.
                workspace.reserve(entries=1, nodes=8)
                self.work(1)
                expanded.add(idx)
                row = self.nodes[idx]
                deps = self._children(row)
                for child in deps:
                    references[child] = references.get(child, 0) + 1
                    pending.append(child)
            try:
                return self._fill_maps(node, m, memo, guard, references)
            except BaseException:
                memo.clear()
                raise

    def fold(self, start: int, count: int, m: int, inlet: int) -> int:
        """Carry across a source cut; reduce a large inlet using a short word."""
        self.require_active()
        guard = self._guard(m)
        if abs(inlet) > guard and count:
            # At most coefficient-sized work. This makes the retained guard
            # independent of the absolute index, prefix collar or wrap count.
            warm = min(count, (abs(inlet).bit_length() + 2) // 3)
            inlet = (m * self.band(start, warm) + inlet) // 10**warm
            start += warm
            count -= warm
        if count and not -guard <= inlet <= guard:
            raise ArithmeticError("carry collar reduction failed")
        for node, repeats in self._chunks(start, count):
            f = CarryMap(1, 0, 10) if node < 0 else self._full(node, m)
            inlet = self._power(f, repeats, guard).at(inlet, guard)
        return inlet

    def _sparse(self, m: int, c: int, a: int, exponent: int, cut: int) -> int:
        if exponent < cut and a:
            carry = self.fold(0, exponent, m, c)
            return self.fold(exponent, cut - exponent, m, carry + a)
        return self.fold(0, cut, m, c)

    def ge(self, origin: RationalOrigin) -> bool:
        self.work(1)
        # Division by a positive power preserves the sign test (negative
        # integers floor to at most -1). No difference integer is built.
        return (
            self._sparse(
                origin.d,
                -origin.c,
                -origin.a,
                origin.exponent,
                max(self.length, origin.exponent + 1),
            )
            >= 0
        )

    def signed_band(
        self, origin: RationalOrigin, m: int, beta: int, start: int, count: int
    ) -> int:
        self.work(1)
        self.bits(4 * count + start.bit_length() + origin.d.bit_length())
        d = origin.d
        qc = (
            floor_decimal_scale(origin.c, start, self.bits)
            if start <= origin.exponent
            else floor_decimal_scale(
                origin.a + floor_decimal_scale(origin.c, origin.exponent, self.bits),
                start - origin.exponent,
                self.bits,
            )
        )
        r = origin.numerator_quotient_mod(start, d, self.bits)
        q = (
            self._sparse(
                m * d, d * beta - m * origin.c, -m * origin.a, origin.exponent, start
            )
            + m * qc
        )
        seam = (q - m * r) // d
        radix: int = 10**count
        return (
            m * (self.band(start, count) - origin.band(start, count, self.bits)) + seam
        ) % radix

    def close(self) -> None:
        if self._closed:
            return
        if self._maps is not None:
            self._maps.dispose()
            self._maps = None
        self._reservation.close()
        self._closed = True


_GRAMMAR_ENTRY_ISSUER = object()


class _GrammarEntryAuthority:
    def __init__(self, issuer: object, lease: SourceCycleLease) -> None:
        if issuer is not _GRAMMAR_ENTRY_ISSUER:
            raise PermissionError("compressed absolute cut requires source issuance")
        self.lease = lease
        self.clock = lease.require_weighted_clock()
        self.coordinates: tuple[object, ...] | None = None


@dataclass(frozen=True, slots=True)
class GrammarEntryCut:
    """A located guarded Entry, with the original compressed absolute index."""

    lease: SourceCycleLease
    query: GrammarIndexQuery
    located: LocatedEntry
    _issuer: _GrammarEntryAuthority = field(repr=False, compare=False)
    _seal: tuple[object, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        if (
            type(self._issuer) is not _GrammarEntryAuthority
            or self._issuer.lease is not self.lease
        ):
            raise PermissionError("compressed absolute cut requires source issuance")
        coordinates = self.coordinates()
        if self._issuer.coordinates is None:
            self._issuer.coordinates = coordinates
        elif self._issuer.coordinates != coordinates:
            raise PermissionError(
                "compressed absolute cut authority has different coordinates"
            )
        object.__setattr__(self, "_seal", coordinates)

    @property
    def exponent(self) -> int:
        return self.located.exponent

    @property
    def coefficient(self) -> int:
        return self.located.sector.leading

    @property
    def operand_bits(self) -> int:
        o = self.located.origin
        return 64 * _words(
            o.a,
            o.c,
            o.d,
            o.exponent,
            self.exponent,
            self.located.multiplier,
            self.located.beta,
        )

    def coordinates(self) -> tuple[object, ...]:
        o = self.located.origin
        return (
            id(self.query),
            self.query.source_binding(),
            id(self._issuer.clock),
            self.coefficient,
            self.exponent,
            o.a,
            o.c,
            o.d,
            o.exponent,
            self.located.multiplier,
            self.located.beta,
        )

    def require_active(self) -> None:
        self.lease.require_active()
        if type(self._issuer) is not _GrammarEntryAuthority:
            raise PermissionError("compressed absolute cut lost its source binding")
        if self.lease.require_weighted_clock() is not self._issuer.clock:
            raise PermissionError("compressed absolute cut lost its issued clock")
        self.query.require_active()
        if (
            self._issuer.lease is not self.lease
            or self._issuer.coordinates != self._seal
            or self._seal != self.coordinates()
        ):
            raise PermissionError("compressed absolute cut lost its source binding")

    def word(
        self, start: int, count: int, *, charge_work: Charge, charge_bits: Charge
    ) -> tuple[int, ...]:
        self.require_active()
        require_integer(start, "decimal digit cut", 0)
        require_integer(count, "decimal band width", 1, 16)
        charge_work(1)
        if start > self.exponent:
            return (0,) * count
        low = min(count, self.exponent - start)
        value = (
            self.query.signed_band(
                self.located.origin,
                self.located.multiplier,
                self.located.beta,
                start,
                low,
            )
            if low
            else 0
        )
        if low < count:
            value += self.coefficient * 10**low
        self.require_active()
        return digits_lsd(value, 10, count)


def locate_grammar_cut(
    lease: SourceCycleLease,
    query: GrammarIndexQuery,
    source: IndexedSourceCycle,
    *,
    charge_work: Charge,
    charge_bits: Charge,
) -> GrammarEntryCut | SignedSourceCut:
    """Issue a grammar cut only from the receiver's authenticated source."""
    from number_compiler.sequences.comma.source_sector_candidate import SignedSourceCut
    from number_compiler.sequences.comma.weighted_index_locator import (
        ORIGIN_INDEX,
        locate_source,
    )

    with lease.checked_index() as issued:
        if issued is not source or query.ledger is not source.ledger:
            raise PermissionError("compressed index belongs to another source")
        query.require_active()
        if (
            query.length <= len(str(ORIGIN_INDEX))
            and query.band(0, len(str(ORIGIN_INDEX))) < ORIGIN_INDEX
        ):
            index = query.band(0, len(str(ORIGIN_INDEX)))
            result = source.select_cut(
                index - 1,
                charge_work=charge_work,
                charge_bits=charge_bits,
                spatial=True,
            )
            return SignedSourceCut(result.value(), 0, 0)
        located = locate_source(
            source.weighted_clock(charge_work, charge_bits),
            source,
            query,
            charge_work,
            charge_bits,
        )
        source.require_active()
        if isinstance(located, LocatedEntry):
            return GrammarEntryCut(
                lease,
                query,
                located,
                _GrammarEntryAuthority(_GRAMMAR_ENTRY_ISSUER, lease),
            )
        return located

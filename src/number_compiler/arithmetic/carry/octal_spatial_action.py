"""Ordered octal carry actions over paired straight-line grammars."""

from __future__ import annotations

import os
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from importlib import import_module
from typing import cast

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp import SLPNode
from number_compiler.arithmetic.automata.slp_walks import iter_symbols
from number_compiler.arithmetic.carry.constant_run import constant_run
from number_compiler.resources.ledger import OwnedMemo
from number_compiler.resources.lifecycle import cleanup_all
from number_compiler.resources.owned_memo import LedgerReservation

_SUMMARY_BUILDS = "xor_rev8_spatial_summary_builds"
_SUMMARY_HITS = "xor_rev8_spatial_summary_hits"
_LEAF_ACTIONS = "xor_rev8_spatial_leaf_actions"
_REPEAT_CARRY_ROWS = "xor_rev8_spatial_repeat_carry_rows"
_REFLECTION_BUILDS = "xor_rev8_spatial_reflection_builds"
_REFLECTION_HITS = "xor_rev8_spatial_reflection_hits"
_CONSTANT_RUNS = "xor_rev8_spatial_constant_run_actions"
_CONSTANT_CARRY_EVALUATIONS = "xor_rev8_spatial_constant_run_carry_evaluations"
_PHYSICAL_HITS = "xor_rev8_spatial_physical_action_hits"
_RETAINED_JOINS = "xor_rev8_spatial_retained_child_joins"
_WORD_ACTIONS = "xor_rev8_spatial_word_actions"
_WORD_HITS = "xor_rev8_spatial_word_hits"
_WORD_COLUMNS = "xor_rev8_spatial_word_columns"


@cache
def _word_kernel() -> Callable[..., tuple[tuple[int, int, int], ...]] | None:
    try:
        module = import_module("number_compiler.kernels._reverse_quotients")
    except ModuleNotFoundError as error:
        if error.name != "number_compiler.kernels._reverse_quotients":
            raise
        return None
    return getattr(module, "octal_word_action", None)


@dataclass(frozen=True, slots=True)
class OctalBlockResult:
    """An untrimmed units-first output, outgoing carries and nonzero extent."""

    root: int
    carry: tuple[int, ...]
    extent: int


@dataclass(frozen=True, slots=True)
class OctalReflectedResult:
    """Outputs in the units-first and reflected sweep charts, respectively."""

    forward: OctalBlockResult
    reflected: OctalBlockResult


_Summary = tuple[OctalBlockResult, ...]


@dataclass(frozen=True, slots=True)
class _PhysicalReceipt:
    source: int
    successor: int
    untrimmed: OctalBlockResult


def _schedule_children(node: SLPNode, schedule: Callable[[int, bool], None]) -> None:
    """Schedule source children in their original low-to-high order."""
    if node.kind == "CONCAT":
        schedule(node.right, False)
        schedule(node.left, False)
    else:
        schedule(node.child, False)


class OctalSpatialAction:
    """One multiplication/XOR action over an aligned source/reflection grammar.

    A source terminal is 8*x+y, with original digit x and reflected digit y.
    Modes 2 and 3 emit x XOR product_digit. Mode 93 emits the XOR of the
    independently carried products by 9 and 3. High carries and zero trimming
    are left to the physical source owner.
    """

    def __init__(self, arena: LedgerSLPArena, multiplier: int) -> None:
        if type(arena) is not LedgerSLPArena:
            raise TypeError("octal spatial action requires its ledgered arena")
        if type(multiplier) is not int or multiplier not in (2, 3, 93):
            raise ValueError("octal multiplier must be 2, 3, or 93")
        self.arena = arena
        self.multiplier = multiplier
        self._bound_multiplier = multiplier
        self.ledger = arena.ledger
        self._generation = arena.node_id_generation
        self._nodes = arena.nodes
        owner = self.ledger.register(
            f"xor-octal-blocks-{multiplier}", "xor_octal_actions"
        )
        self._memo: OwnedMemo[
            int | tuple[int] | tuple[int, int, int], _Summary | _PhysicalReceipt
        ] = OwnedMemo(self.ledger, owner, nodes_per_entry=3 * self._state_count)
        self._physical_keys: tuple[tuple[int], ...] = ()
        self._scratch_owner = self.ledger.register(
            f"xor-octal-block-work-{multiplier}", "temporary_work"
        )
        self._reflections: OwnedMemo[int, int] | None = None

    @property
    def _state_count(self) -> int:
        return 27 if self.multiplier == 93 else self.multiplier

    def _check_source(self, root: int) -> None:
        if (
            self.multiplier != self._bound_multiplier
            or self.arena.nodes is not self._nodes
            or self.arena.node_id_generation != self._generation
            or self.arena.node_storage_poisoned
        ):
            raise RuntimeError("octal spatial action lost its source binding")
        self.arena.empty()
        if type(root) is not int or not 0 <= root < len(self.arena.nodes):
            raise ValueError("invalid paired source root")

    def physical_successor(self, root: int) -> int | None:
        """Return a physical row already issued by this source action owner."""
        self._check_source(root)
        receipt = self._memo.get((root,))
        if isinstance(receipt, _PhysicalReceipt) and receipt.source == root:
            self.ledger.bump(_PHYSICAL_HITS)
            return receipt.successor
        return None

    def remember_physical_successor(
        self, root: int, successor: int, untrimmed: OctalBlockResult
    ) -> None:
        """Retain two complete source-to-successor actions in the existing memo."""
        self._check_source(root)
        self._check_source(successor)
        self._check_source(untrimmed.root)
        self._state(untrimmed.carry)
        # Do not consume optional cache capacity from a bounded caller.
        if (
            self.ledger.max_nodes is not None
            or self.ledger.max_cache_entries is not None
        ):
            return
        key = (root,)
        if key not in self._physical_keys:
            if len(self._physical_keys) == 2:
                oldest = self._physical_keys[0]
                try:
                    del self._memo[oldest]
                finally:
                    if oldest not in self._memo:
                        self._physical_keys = self._physical_keys[1:]
            try:
                self._memo[key] = _PhysicalReceipt(root, successor, untrimmed)
            finally:
                if key in self._memo:
                    self._physical_keys = (*self._physical_keys, key)

    def apply_physical_intervals(
        self,
        root: int,
        fold: Callable[
            [
                LedgerReservation,
                Callable[[tuple[int, ...], tuple[int, ...]], _Summary],
                Callable[[_Summary, _Summary], _Summary],
                Callable[[_Summary, int], _Summary],
            ],
            _Summary | None,
        ],
    ) -> OctalBlockResult | None:
        """Fold a finite native response from both physical source directions."""
        self._check_source(root)
        if (
            self.multiplier not in (2, 3)
            or os.environ.get("NUMBER_COMPILER_REV8_WORD_RAM") != "1"
            or self.ledger.max_nodes is not None
            or self.ledger.max_cache_entries is not None
        ):
            return None
        kernel = _word_kernel()
        if kernel is None:
            return None

        def leaf(source: tuple[int, ...], reflected: tuple[int, ...]) -> _Summary:
            width = len(source)
            if not 1 <= width <= 20 or len(reflected) != width:
                raise ValueError("invalid native physical interval")
            if any(not 0 <= d < 8 for d in source + reflected):
                raise ValueError("invalid native physical digit")
            x = sum(d << (3 * i) for i, d in enumerate(source))
            y = sum(d << (3 * i) for i, d in enumerate(reflected))
            raw = kernel(x, y, width, self.multiplier)
            if len(raw) != self._state_count:
                raise RuntimeError("invalid native octal action receipt")
            rows: list[OctalBlockResult] = []
            for digits, outlet, extent in raw:
                if (
                    not 0 <= digits < 1 << (3 * width)
                    or not 0 <= outlet < self._state_count
                    or extent != (digits.bit_length() + 2) // 3
                ):
                    raise RuntimeError("invalid native octal action row")
                result = self.arena.word(
                    tuple((digits >> (3 * i)) & 7 for i in range(width))
                )
                rows.append(OctalBlockResult(result, (outlet,), extent))
            self.ledger.bump(_WORD_ACTIONS)
            self.ledger.bump(_WORD_COLUMNS, width)
            return tuple(rows)

        with LedgerReservation(self.ledger, self._scratch_owner) as work:
            result = fold(
                work,
                leaf,
                self._join,
                lambda value, copies: (
                    value if copies == 1 else self._repeat(value, copies)
                ),
            )
            return None if result is None else result[0]

    def _carry(self, state: int) -> tuple[int, ...]:
        return divmod(state, 3) if self.multiplier == 93 else (state,)

    def _state(self, carry: tuple[int, ...]) -> int:
        if type(carry) is not tuple or any(type(c) is not int for c in carry):
            raise ValueError("octal carries must be an exact integer tuple")
        if self.multiplier == 93:
            if len(carry) != 2 or not 0 <= carry[0] <= 8 or not 0 <= carry[1] <= 2:
                raise ValueError("paired octal carries are outside their domains")
            return 3 * carry[0] + carry[1]
        if len(carry) != 1 or not 0 <= carry[0] < self.multiplier:
            raise ValueError("octal carry is outside its domain")
        return carry[0]

    def _identity(self) -> _Summary:
        return tuple(
            OctalBlockResult(self.arena.empty(), self._carry(state), 0)
            for state in range(self._state_count)
        )

    def _terminal(self, symbol: int) -> _Summary:
        if type(symbol) is not int or not 0 <= symbol < 64:
            raise ValueError("aligned octal pair is outside 0..63")
        x, y = divmod(symbol, 8)
        rows: list[OctalBlockResult] = []
        for state in range(self._state_count):
            carry: tuple[int, ...]
            if self.multiplier == 93:
                c9, c3 = self._carry(state)
                out9, digit9 = divmod(9 * y + c9, 8)
                out3, digit3 = divmod(3 * y + c3, 8)
                digit = digit9 ^ digit3
                carry = (out9, out3)
            else:
                outgoing, digit = divmod(self.multiplier * y + state, 8)
                digit ^= x
                carry = (outgoing,)
            rows.append(
                OctalBlockResult(self.arena.terminal(digit), carry, int(bool(digit)))
            )
        self.ledger.bump(_LEAF_ACTIONS, self._state_count)
        return tuple(rows)

    def _word_action(self, root: int, width: int) -> _Summary | None:
        # Finite Word-RAM leaves only. A retained child join takes precedence;
        # arbitrary repeats remain symbolic in the existing owner.
        if (
            not 8 <= width <= 20
            or self.ledger.max_nodes is not None
            or self.ledger.max_cache_entries is not None
            or os.environ.get("NUMBER_COMPILER_REV8_WORD_RAM") != "1"
        ):
            return None
        kernel = _word_kernel()
        if kernel is None:
            return None
        x = y = 0
        with LedgerReservation(self.ledger, self._scratch_owner) as scratch:
            scratch.reserve(nodes=4 * width + 3 * self._state_count)
            for i, symbol in enumerate(
                iter_symbols(
                    self.arena,
                    root,
                    ledger=self.ledger,
                    owner=self._scratch_owner,
                    task_entries=0,
                )
            ):
                if type(symbol) is not int or not 0 <= symbol < 64:
                    raise ValueError("aligned octal pair is outside 0..63")
                a, b = divmod(symbol, 8)
                x |= a << (3 * i)
                y |= b << (3 * i)
            # In mode 93 the original digit is not observed. Normalize before
            # lookup, rather than interning a new action for each such alias.
            if self.multiplier == 93:
                x = 0
            key = (width, x, y)
            self.ledger.bump(_WORD_COLUMNS, width)
            cached = self._memo.get(key)
            if isinstance(cached, tuple):
                self.ledger.bump(_WORD_HITS)
                return cached
            raw = kernel(x, y, width, self.multiplier)
            if len(raw) != self._state_count:
                raise RuntimeError("invalid native octal action receipt")
            rows: list[OctalBlockResult] = []
            for digits, outlet, extent in raw:
                if (
                    not 0 <= digits < 1 << (3 * width)
                    or not 0 <= outlet < self._state_count
                    or extent != (digits.bit_length() + 2) // 3
                ):
                    raise RuntimeError("invalid native octal action row")
                result = self.arena.word(
                    tuple((digits >> (3 * i)) & 7 for i in range(width))
                )
                rows.append(OctalBlockResult(result, self._carry(outlet), extent))
            summary = tuple(rows)
            self._memo[key] = summary
            self.ledger.bump(_WORD_ACTIONS)
            return summary

    def _constant_run(self, symbol: int, count: int) -> _Summary:
        """Issue all carry responses directly from one aligned constant pair."""
        source, reflected = divmod(symbol, 8)
        rows: list[OctalBlockResult] = []
        evaluations = 0
        for inlet in range(self.multiplier):
            run = constant_run(
                8, self.multiplier, reflected, inlet, count, xor_digit=source
            )
            evaluations += run.evaluations
            prefix = self.arena.word(run.prefix)
            tail = (
                self.arena.repeat(self.arena.terminal(run.digit), run.repetitions)
                if run.repetitions
                else self.arena.empty()
            )
            rows.append(
                OctalBlockResult(
                    self.arena.concat(prefix, tail), (run.carry,), run.extent
                )
            )
        self.ledger.bump(_CONSTANT_RUNS)
        self.ledger.bump(_CONSTANT_CARRY_EVALUATIONS, evaluations)
        return tuple(rows)

    def _join(self, lower: _Summary, upper: _Summary) -> _Summary:
        rows: list[OctalBlockResult] = []
        for left in lower:
            right = upper[self._state(left.carry)]
            length = self.arena.nodes[left.root].length
            extent = length + right.extent if right.extent else left.extent
            rows.append(
                OctalBlockResult(
                    self.arena.concat(left.root, right.root), right.carry, extent
                )
            )
        return tuple(rows)

    def _repeat(self, summary: _Summary, count: int) -> _Summary:
        rows: list[OctalBlockResult] = []
        for initial in range(self._state_count):
            states: list[int] = []
            seen: dict[int, int] = {}
            state = initial
            while state not in seen and len(states) < count:
                seen[state] = len(states)
                states.append(state)
                state = self._state(summary[state].carry)
            if len(states) == count:
                prefix, cycle, copies, tail = states, [], 0, []
            else:
                opening = seen[state]
                prefix, cycle = states[:opening], states[opening:]
                copies, remainder = divmod(count - opening, len(cycle))
                tail = cycle[:remainder]
                state = state if not tail else self._state(summary[tail[-1]].carry)

            root, extent = self.arena.empty(), 0
            for section, repeats in ((prefix, 1), (cycle, copies), (tail, 1)):
                if not section or not repeats:
                    continue
                block = self.arena.empty()
                block_extent = 0
                for item in section:
                    row = summary[item]
                    if row.extent:
                        block_extent = self.arena.nodes[block].length + row.extent
                    block = self.arena.concat(block, row.root)
                if block_extent:
                    extent = (
                        self.arena.nodes[root].length
                        + (repeats - 1) * self.arena.nodes[block].length
                        + block_extent
                    )
                root = self.arena.concat(root, self.arena.repeat(block, repeats))
            rows.append(OctalBlockResult(root, self._carry(state), extent))
        self.ledger.bump(_REPEAT_CARRY_ROWS, len(rows))
        return tuple(rows)

    def apply(self, root: int, inlet: tuple[int, ...] = (0,)) -> OctalBlockResult:
        """Apply a sourced block while preserving its exact ordered carries."""
        self._check_source(root)
        state = self._state(inlet)
        cached = self._memo.get(root)
        if isinstance(cached, tuple):
            self.ledger.bump(_SUMMARY_HITS)
            return cached[state]

        # Cache each complete node action before opening its children. A
        # failure can leave reusable completed actions, each with its own
        # ledger reservation, while pending work is released by the context.
        with LedgerReservation(self.ledger, self._scratch_owner) as reservation:
            reservation.reserve(nodes=5 * self._state_count)
            tasks: list[tuple[int, bool]] = []

            def schedule(node_id: int, ready: bool) -> None:
                reservation.reserve(nodes=1)
                tasks.append((node_id, ready))

            schedule(root, False)
            while tasks:
                node_id, ready = tasks.pop()
                reservation.release(nodes=1)
                if node_id in self._memo:
                    self.ledger.bump(_SUMMARY_HITS)
                    continue
                node = self.arena.nodes[node_id]
                if (
                    node.kind == "REPEAT"
                    and self.multiplier != 93
                    and self.arena.nodes[node.child].kind == "TERM"
                ):
                    summary = self._constant_run(
                        self.arena.nodes[node.child].symbol, node.count
                    )
                    self._memo[node_id] = summary
                    self.ledger.bump(_SUMMARY_BUILDS)
                    continue
                if not ready and node.kind == "CONCAT":
                    lower = self._memo.get(node.left)
                    upper = self._memo.get(node.right)
                    if isinstance(lower, tuple) and isinstance(upper, tuple):
                        if (
                            self.ledger.max_nodes is not None
                            or self.ledger.max_cache_entries is not None
                        ):
                            empty = self.arena.empty()
                            pending_pairs: set[tuple[int, int]] = set()
                            for left in lower:
                                right = upper[self._state(left.carry)]
                                if (
                                    left.root != empty
                                    and right.root != empty
                                    and self.arena.find_concat(left.root, right.root)
                                    is None
                                ):
                                    pending_pairs.add((left.root, right.root))
                            # At most one pair per carry state fits within the
                            # existing five-node-per-state scratch reservation.
                            # Check before a partial interner admission can
                            # invalidate the retained child node IDs.
                            self.ledger.check_capacity(
                                entries=2 * len(pending_pairs) + 1,
                                nodes=len(pending_pairs) + 3 * self._state_count,
                            )
                            del pending_pairs
                        summary = self._join(lower, upper)
                        self._memo[node_id] = summary
                        self.ledger.bump(_SUMMARY_BUILDS)
                        self.ledger.bump(_RETAINED_JOINS)
                        continue
                if not ready and node.kind == "CONCAT":
                    word = self._word_action(node_id, node.length)
                    if word is not None:
                        self._memo[node_id] = word
                        self.ledger.bump(_SUMMARY_BUILDS)
                        continue
                if not ready and node.kind in ("CONCAT", "REPEAT"):
                    schedule(node_id, True)
                    _schedule_children(node, schedule)
                    continue
                if node.kind == "EMPTY":
                    summary = self._identity()
                elif node.kind == "TERM":
                    summary = self._terminal(node.symbol)
                elif node.kind == "CONCAT":
                    summary = self._join(
                        cast(_Summary, self._memo[node.left]),
                        cast(_Summary, self._memo[node.right]),
                    )
                elif node.kind == "REPEAT":
                    summary = self._repeat(
                        cast(_Summary, self._memo[node.child]), node.count
                    )
                else:
                    raise ValueError("unknown paired SLP node kind")
                self._memo[node_id] = summary
                self.ledger.bump(_SUMMARY_BUILDS)
        return cast(_Summary, self._memo[root])[state]

    def apply_reflected(
        self,
        root: int,
        forward_inlet: tuple[int, ...] = (0,),
        reflected_inlet: tuple[int, ...] = (0,),
    ) -> OctalReflectedResult:
        """Compose both directional carries over the same aligned source block.

        The reflected result is in reverse-column order. Its input is the
        original aligned block traversed backwards with each digit pair
        swapped. Callers apply the physical overflow and trim after joining
        both charts.
        """
        self._state(forward_inlet)
        self._state(reflected_inlet)
        forward = self.apply(root, forward_inlet)
        if self._reflections is None:
            owner = self.ledger.register(
                f"xor-octal-reflections-{self.multiplier}", "xor_octal_actions"
            )
            self._reflections = OwnedMemo(self.ledger, owner, nodes_per_entry=1)
        memo = self._reflections
        with LedgerReservation(self.ledger, self._scratch_owner) as reservation:
            pending: list[tuple[int, bool]] = []

            def schedule(node_id: int, ready: bool) -> None:
                reservation.reserve(nodes=1)
                pending.append((node_id, ready))

            schedule(root, False)
            while pending:
                node_id, ready = pending.pop()
                reservation.release(nodes=1)
                if node_id in memo:
                    self.ledger.bump(_REFLECTION_HITS)
                    continue
                node = self.arena.nodes[node_id]
                if not ready and node.kind in ("CONCAT", "REPEAT"):
                    schedule(node_id, True)
                    _schedule_children(node, schedule)
                    continue
                if node.kind == "EMPTY":
                    result = self.arena.empty()
                elif node.kind == "TERM":
                    x, y = divmod(node.symbol, 8)
                    result = self.arena.terminal(8 * y + x)
                elif node.kind == "CONCAT":
                    result = self.arena.concat(memo[node.right], memo[node.left])
                elif node.kind == "REPEAT":
                    result = self.arena.repeat(memo[node.child], node.count)
                else:
                    raise ValueError("unknown paired SLP node kind")
                memo[node_id] = result
                self.ledger.bump(_REFLECTION_BUILDS)
        return OctalReflectedResult(forward, self.apply(memo[root], reflected_inlet))

    def dispose(self) -> None:
        cleanups = [self._memo.dispose]
        if self._reflections is not None:
            cleanups.append(self._reflections.dispose)
        cleanup_all(cleanups)

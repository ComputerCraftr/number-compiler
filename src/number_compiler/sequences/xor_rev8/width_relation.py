"""Carry and zero-output relations for source-owned XOR3 octal words."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import fold_slp_dag
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.morphism_core import binary_power
from number_compiler.resources.owned_memo import LedgerReservation

from .reflected_grammar import pair_reflected_word

_RELATION_NODES = "xor_rev8_width_relation_nodes"
_RELATION_DESCENTS = "xor_rev8_width_relation_descents"


@dataclass(frozen=True, slots=True)
class ZeroRelation:
    """The actual carry map and the inputs producing only zero digits."""

    exits: tuple[int, int, int]
    zero_mask: int

    def __post_init__(self) -> None:
        if (
            type(self.exits) is not tuple
            or len(self.exits) != 3
            or any(type(value) is not int or not 0 <= value < 3 for value in self.exits)
            or type(self.zero_mask) is not int
            or not 0 <= self.zero_mask < 8
        ):
            raise ValueError("invalid octal carry and zero-output relation")

    def then(self, upper: ZeroRelation) -> ZeroRelation:
        exits = tuple(upper.exits[self.exits[inlet]] for inlet in range(3))
        zeros = 0
        for inlet in range(3):
            if self.zero_mask & (1 << inlet) and upper.zero_mask & (
                1 << self.exits[inlet]
            ):
                zeros |= 1 << inlet
        return ZeroRelation((exits[0], exits[1], exits[2]), zeros)


_IDENTITY = ZeroRelation((0, 1, 2), 7)


def octal_cell_relation(symbol: int) -> ZeroRelation:
    """Return the exact carry and zero-output relation for one paired cell."""
    symbol = require_integer(symbol, "octal paired cell", 0, 63)
    source, reflected = divmod(symbol, 8)
    exits: list[int] = []
    zero_mask = 0
    for inlet in range(3):
        carry, digit = divmod(3 * reflected + inlet, 8)
        exits.append(carry)
        if source ^ digit == 0:
            zero_mask |= 1 << inlet
    return ZeroRelation((exits[0], exits[1], exits[2]), zero_mask)


def _power(action: ZeroRelation, count: int) -> ZeroRelation:
    return binary_power(
        action, count, identity=_IDENTITY, compose=ZeroRelation.then
    ).value


def physical_next_width(
    arena: LedgerSLPArena, source_root: int, scratch: int
) -> tuple[int, int]:
    """Read normalized next width and head digit without building an output word."""
    if type(arena) is not LedgerSLPArena:
        raise TypeError("octal width requires its source arena")
    source_root = require_integer(
        source_root, "octal source root", 0, len(arena.nodes) - 1
    )
    arena.empty()
    generation = arena.node_id_generation
    source_node = arena.nodes[source_root]
    if source_node.length == 0 or (
        source_node.length > 1
        and symbol_at(arena, source_root, source_node.length - 1) == 0
    ):
        raise ValueError("octal width source is not physically normalized")
    paired = pair_reflected_word(arena, source_root, scratch)
    paired_node = arena.nodes[paired]
    nodes = arena.nodes
    with LedgerReservation(arena.ledger, scratch) as work:

        def reserve_task(amount: int) -> None:
            work.reserve(nodes=amount)

        def release_task(amount: int) -> None:
            work.release(nodes=amount)

        def evaluate(_node: int) -> None:
            work.reserve(nodes=5)
            arena.ledger.bump(_RELATION_NODES)

        actions = fold_slp_dag(
            arena,
            paired,
            empty_value=_IDENTITY,
            terminal_value=octal_cell_relation,
            concatenate=ZeroRelation.then,
            repeat=_power,
            on_schedule=reserve_task,
            on_unschedule=release_task,
            on_evaluate=evaluate,
        )
        if (
            arena.node_id_generation != generation
            or arena.nodes[source_root] is not source_node
            or arena.nodes[paired] is not paired_node
        ):
            raise ValueError("octal width lost its source binding")
        total = actions[paired]
        carry = total.exits[0]
        if carry:
            return paired_node.length + 1, carry
        if total.zero_mask & 1:
            return 1, 0
        node_id, inlet, offset, copies = paired, 0, 0, 1
        while True:
            arena.ledger.bump(_RELATION_DESCENTS)
            node = nodes[node_id]
            if node.kind == "REPEAT" and copies == 1:
                node_id, copies = node.child, node.count
                continue
            if copies > 1:
                left_count = copies // 2
                left = _power(actions[node_id], left_count)
                right_count = copies - left_count
                right = _power(actions[node_id], right_count)
                next_carry = left.exits[inlet]
                if not right.zero_mask & (1 << next_carry):
                    offset += left_count * node.length
                    inlet, copies = next_carry, right_count
                else:
                    copies = left_count
                continue
            if node.kind == "CONCAT":
                left = actions[node.left]
                right_inlet = left.exits[inlet]
                if not actions[node.right].zero_mask & (1 << right_inlet):
                    offset += nodes[node.left].length
                    node_id, inlet = node.right, right_inlet
                else:
                    node_id = node.left
                continue
            if node.kind != "TERM":
                raise ValueError("nonzero octal output has no terminal")
            source, reflected = divmod(node.symbol, 8)
            digit = source ^ ((3 * reflected + inlet) % 8)
            if digit == 0:
                raise ValueError("octal zero relation lost its output")
            if (
                arena.node_id_generation != generation
                or arena.nodes[source_root] is not source_node
                or arena.nodes[paired] is not paired_node
            ):
                raise ValueError("octal width lost its source binding")
            return offset + 1, digit

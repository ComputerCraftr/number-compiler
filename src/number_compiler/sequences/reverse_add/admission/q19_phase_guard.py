"""Bounded source-bound finite Q19 guard over the initial folded grammar."""

from __future__ import annotations

from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.slp_interval import fold_slp_interval
from number_compiler.arithmetic.carry.native_reverse_actions import (
    guarded_phase_grammar,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.metric_keys import native_reverse as keys
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


class _Budget(Exception):
    pass


def initial_phase_guard(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    steps: int,
    k: int,
    budget: int,
) -> tuple[bool, int, int] | None:
    """Check only an initial 98 source; unresolved masks grant no authority."""
    if source is not owner.initial or steps < 4 or steps % 2 or budget < 24:
        return None
    digits = owner.initial_digits
    width = len(digits)
    if width < 2 * k + 1 or digits[0] != 8 or digits[-1] != 9:
        return None
    owner.validate_issued_occurrence(source)
    arena = owner.arena
    if len(arena.nodes) * 4 >= width // 2:
        cut = width // 2 - 1
        if cut >= budget // 3:
            return None
        try:
            with owner.ledger.reservation(owner.scratch_owner, nodes=cut):
                interior = bytes(
                    digits[i] + digits[width - 1 - i] for i in range(1, cut + 1)
                )
                out = guarded_phase_grammar(
                    owner.ledger,
                    owner.scratch_owner,
                    interior,
                    (),
                    steps // 2,
                    budget - cut,
                )
                if out is None:
                    return False, cut, cut
                mask, native_work, details = out
                owner.validate_issued_occurrence(source)
                return (
                    mask == 2 and bool(details["fused_diagonals"]),
                    cut + native_work,
                    cut,
                )
        except BlockContextBudgetExceeded:
            return None
    program: list[tuple[int, int, int]] = []
    ids: dict[tuple[int, int, int], int] = {}
    full: dict[int, int] = {}
    work = 0
    limit = budget // 3

    def charge() -> None:
        nonlocal work
        work += 1
        if work + len(program) >= limit:
            raise _Budget

    def intern(key: tuple[int, int, int]) -> int:
        found = ids.get(key)
        if found is None:
            charge()
            found = len(program)
            ids[key] = found
            program.append(key)
        return found

    def cat(a: int, b: int) -> int:
        return b if a < 0 else a if b < 0 else intern((1, a, b))

    def repeat(a: int, n: int) -> int:
        return -1 if a < 0 or not n else a if n == 1 else intern((2, a, n))

    def whole(node_id: int, reverse: bool) -> int:
        if reverse:
            raise ValueError("unexpected reverse source")
        pending = [node_id]
        while pending:
            charge()
            q = pending[-1]
            if q in full:
                pending.pop()
                continue
            node = arena.nodes[q]
            if node.kind == "CONCAT":
                if node.left not in full:
                    pending.append(node.left)
                    continue
                if node.right not in full:
                    pending.append(node.right)
                    continue
                result = cat(full[node.left], full[node.right])
            elif node.kind == "REPEAT":
                if node.child not in full:
                    pending.append(node.child)
                    continue
                result = repeat(full[node.child], node.count)
            elif node.kind == "TERM":
                if not 0 <= node.symbol < 19:
                    raise ValueError("foreign guard symbol")
                result = intern((0, node.symbol, 0))
            elif node.kind == "EMPTY":
                result = -1
            else:
                raise ValueError("invalid source grammar")
            full[q] = result
            pending.pop()
        return full[node_id]

    try:
        with owner.ledger.reservation(
            owner.scratch_owner, nodes=32 * limit, entries=8 * limit
        ):
            root = fold_slp_interval(
                arena,
                source.root,
                3,
                width // 2 + 1,
                identity=-1,
                length=lambda q: arena.nodes[q].length,
                full_value=whole,
                compose=cat,
                repeat=repeat,
                on_visit=charge,
            )
            if root < 0:
                return None
            program.append((2, root, 1))
            used = work + len(program)
            owner.ledger.bump(keys.Q19_PHASE_GRAMMAR_EXPORT_WORK, used)
            out = guarded_phase_grammar(
                owner.ledger,
                owner.scratch_owner,
                bytes((digits[1] + digits[-2],)),
                tuple(program),
                steps // 2,
                budget - used,
            )
            if out is None:
                return False, used, used
            mask, native_work, details = out
            owner.validate_issued_occurrence(source)
            return (
                mask == 2 and bool(details["fused_diagonals"]),
                used + native_work,
                used,
            )
    except _Budget:
        used = min(budget, work + len(program))
        return False, used, used
    except BlockContextBudgetExceeded:
        return None


def fill_phase_outer(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    steps: int,
    k: int,
    budget: int,
    outer: list[tuple[int, int] | None],
    windows: list[BorderTile | None],
) -> tuple[bool, int, int] | None:
    """Fill only unresolved physical ports after the source guard succeeds."""
    guarded = initial_phase_guard(owner, source, steps, k, budget)
    if guarded is None:
        return None
    if not guarded[0]:
        return guarded
    for index, pair in enumerate(((9, 8), (1, 7)) * (steps // 2) + ((9, 8),)):
        if outer[index] is not None and outer[index] != pair:
            raise ValueError("Q19 phase guard disagrees with known border")
        outer[index] = pair
        if k == 1:
            tile = BorderTile(1, *pair)
            if windows[index] is not None and windows[index] != tile:
                raise ValueError("Q19 phase guard disagrees with known tile")
            windows[index] = tile
    return guarded

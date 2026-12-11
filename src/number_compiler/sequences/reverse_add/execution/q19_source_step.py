"""Source-conditioned, one-step Q19 actions on the existing output SLP.

A birth response excludes its first seam: (A_first, B_last, inner grammar).
A quiet response keeps its complete output grammar.  The four rows are the
actual correlated carry ports, never a list of chronological width choices.
Repeated children use the idempotent directional carry maps.  This is a
spatial issuer for a *single* authenticated successor, not a temporal period.
"""

from __future__ import annotations

from typing import NamedTuple

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_interval import (
    fold_slp_dag,
    fold_slp_interval,
)
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.resources.owned_memo import LedgerReservation


class _Face(NamedTuple):
    first: int
    last: int
    root: int


class _Action(NamedTuple):
    width: int
    forward: tuple[int, int]
    backward: tuple[int, int]
    rows: tuple[_Face, ...]

    def at(self, a: int, b: int) -> _Face:
        return self.rows[2 * a + b]


def _carry(s: int, c: int) -> int:
    return int(s + c >= 10)


def source_step_root(
    arena: LedgerSLPArena, root: int, width: int, birth: bool, scratch_owner: int
) -> int:
    """Return the exact next encoded pair root, or reject a mismatched guard.

    The caller owns the source seal and unpublished-suffix transaction. The
    lower-level operation checks geometry, terminal alphabet, physical hinge,
    and birth against the full directional relation before issuing the root.
    """
    n = width // 2
    odd = width & 1
    if (
        n < 1
        or arena.nodes[root].length != n + odd + 2
        or symbol_at(arena, root, 0) != 19 + odd
        or symbol_at(arena, root, n + odd + 1) != 21
    ):
        raise ValueError("invalid Q19 source-step chart")
    center = symbol_at(arena, root, n + 1) if odd else -1
    if odd and (not 0 <= center <= 18 or center % 2):
        raise ValueError("invalid Q19 source-step center")
    empty = arena.empty()
    identity = _Action(0, (0, 1), (0, 1), ())

    def cat(a: int, b: int) -> int:
        if a == empty or b == empty:
            return a if b == empty else b
        x, y = arena.nodes[a], arena.nodes[b]
        u, count_u = (x.child, x.count) if x.kind == "REPEAT" else (a, 1)
        v, count_v = (y.child, y.count) if y.kind == "REPEAT" else (b, 1)
        return arena.repeat(u, count_u + count_v) if u == v else arena.concat(a, b)

    def symbol(s: int) -> int:
        if not 0 <= s <= 18:
            raise ValueError("Q19 successor coefficient escaped its alphabet")
        return arena.terminal(s)

    def atom(s: int) -> _Action:
        if not 0 <= s <= 18:
            raise ValueError("Q19 source-step coefficient escaped its alphabet")
        ports = (_carry(s, 0), _carry(s, 1))
        rows: list[_Face] = []
        for a in range(2):
            for b in range(2):
                f, r = ports[a], ports[b]
                if birth:
                    x, delta = s - 9 * f, r - f
                    rows.append(_Face(x + delta, x - 10 * delta, empty))
                else:
                    rows.append(_Face(0, 0, symbol(2 * s + a + b - 10 * (f + r))))
        return _Action(1, ports, ports, tuple(rows))

    def join_face(u: _Face, v: _Face) -> _Face:
        seam = symbol(u.last + v.first) if birth else empty
        return _Face(u.first, v.last, cat(cat(u.root, seam), v.root))

    def join(u: _Action, v: _Action) -> _Action:
        if not u.width or not v.width:
            return u if not v.width else v
        rows = tuple(
            join_face(u.at(a, v.backward[b]), v.at(u.forward[a], b))
            for a in range(2)
            for b in range(2)
        )
        return _Action(
            u.width + v.width,
            (v.forward[u.forward[0]], v.forward[u.forward[1]]),
            (u.backward[v.backward[0]], u.backward[v.backward[1]]),
            rows,
        )

    def repeat(u: _Action, count: int) -> _Action:
        if not count or not u.width:
            return identity
        if count == 1:
            return u
        rows: list[_Face] = []
        # Every nonempty decimal carry map is idempotent. Only the first
        # and last copies can see exterior ports different from the common
        # middle context. No loop over the repeat extent (even its bits).
        for a in range(2):
            for b in range(2):
                f, r = u.forward[a], u.backward[b]
                left, right, middle = u.at(a, r), u.at(f, b), u.at(f, r)
                if count > 2:
                    if birth:
                        seam = symbol(middle.last + middle.first)
                        inside = cat(
                            arena.repeat(cat(middle.root, seam), count - 3),
                            middle.root,
                        )
                    else:
                        inside = arena.repeat(middle.root, count - 2)
                    left = join_face(left, _Face(middle.first, middle.last, inside))
                rows.append(join_face(left, right))
        return _Action(count * u.width, u.forward, u.backward, tuple(rows))

    ledger = arena.ledger
    with LedgerReservation(ledger, scratch_owner) as scratch:
        # Slice the pair region structurally. The interval walker retains at
        # most three pending children per ancestor, independent of width.
        scratch.reserve(nodes=8 * (len(arena.nodes) + 1))
        pair_root = fold_slp_interval(
            arena,
            root,
            1,
            1 + n,
            identity=empty,
            length=lambda i: arena.nodes[i].length,
            full_value=lambda i, _reverse: i,
            compose=cat,
            repeat=arena.repeat,
        )
        scratch.reserve(nodes=128)
        actions = fold_slp_dag(
            arena,
            pair_root,
            empty_value=identity,
            terminal_value=atom,
            concatenate=join,
            repeat=repeat,
            on_schedule=lambda k: scratch.reserve(nodes=2 * k, entries=k),
            on_unschedule=lambda k: scratch.release(nodes=2 * k, entries=k),
            on_evaluate=lambda _i: scratch.reserve(nodes=48, entries=1),
        )
        action = actions[pair_root]
        if action.width != n:
            raise ValueError("Q19 source-step lost the folded extent")
        f = action.forward[0]
        middle = center + f if odd else f
        b = middle // 10 if odd else f
        if action.backward[b] != int(birth):
            raise ValueError(
                "Q19 source-step growth guard disagrees with physical hinge"
            )
        face = action.at(0, b)
        if birth:
            body = cat(symbol(face.first), face.root)
            body = cat(
                body,
                symbol(face.last + center - 9 * (center >= 10))
                if odd
                else symbol(2 * face.last),
            )
        else:
            body = face.root
            if odd:
                body = cat(body, symbol(2 * (middle % 10)))
        new_parity = odd ^ int(birth)
        endpoint = cat(cat(arena.terminal(19 + new_parity), body), arena.terminal(21))
        if arena.nodes[endpoint].length != (width + int(birth) + 1) // 2 + 2:
            raise AssertionError("Q19 source-step changed geometric extent")
        ledger.bump(keys.REVERSE_Q19_SOURCE_STEP_NODES, len(actions))
        return endpoint

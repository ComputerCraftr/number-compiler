"""Ordered first-birth carry action on the admitted Q19 pair grammar.

A block has a left input (forward carry, preceding residue) and a right
input (reflected carry, next-layer carry).  Composition preserves all four
right sheets.  Neither a physical successor row nor a temporal word is
needed.  Only the first birth is admitted by this law.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.lucas_tensor import (
    BooleanFactor,
    contract_lucas_coefficient,
)
from number_compiler.arithmetic.automata.slp_interval import (
    first_hit_slp_interval,
    fold_slp_dag,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )

# A row is two bytes: forward state (0..19), packed map of four ordered
# right sheets (u + 2*v -> u' + 2*v'). The code contains no length.
_ID_MAP = 0b11100100
_IDENTITY = bytes(v for i in range(20) for v in (i, _ID_MAP))


def atom(pair: int) -> bytes:
    if not 0 <= pair <= 18:
        return _IDENTITY  # authenticated grammar's end/parity tags
    result = bytearray()
    for c in range(2):
        for prior in range(10):
            low = (pair + c) % 10
            forward = 10 * ((pair + c) // 10) + pair % 10
            backward = 0
            for sheet in range(4):
                u = (pair + (sheet & 1)) // 10
                v = (low + (prior + u) % 10 + (sheet >> 1)) // 10
                backward |= (u + 2 * v) << (2 * sheet)
            result.extend((forward, backward))
    return bytes(result)


def compose(left: bytes, right: bytes) -> bytes:
    result = bytearray()
    for state in range(20):
        forward, a = left[2 * state : 2 * state + 2]
        following, b = right[2 * forward : 2 * forward + 2]
        result.extend(
            (
                following,
                sum(
                    ((a >> (2 * ((b >> (2 * i)) & 3))) & 3) << (2 * i) for i in range(4)
                ),
            )
        )
    return bytes(result)


# A forward orbit has at most 19 transient edges and a cycle of length
# <=20. Over one forward cycle the backward sheet map is a function on
# four points: at most three transient iterations and period dividing 12.
# Thus all powers past 19+3*20 share a fixed, occurrence-free congruence.
_BIRTH_POWER_ENTRY = 80
_BIRTH_POWER_PERIOD = 12 * 232_792_560  # 12*lcm(1,...,20)


def reduce_birth_power(count: int) -> int:
    """Reduce an external spatial repetition exponent before powering."""
    if type(count) is not int or count < 0:
        raise ValueError("invalid Q19 birth repetition exponent")
    if count < _BIRTH_POWER_ENTRY:
        return count
    return _BIRTH_POWER_ENTRY + (count - _BIRTH_POWER_ENTRY) % _BIRTH_POWER_PERIOD


def support(action: bytes, state: int) -> int:
    """Exact output support, with ordered reflected/next-layer inlets."""
    b = action[2 * state + 1]
    mask = 0
    for i in range(4):
        mask |= 1 << ((b >> (2 * i + 1)) & 1)
    return mask


def cauchy_support(action: bytes, state: int) -> tuple[int, int, int]:
    """Lift the exact four-sheet count; parity would cancel two witnesses."""
    b = action[2 * state + 1]
    values = tuple((b >> (2 * i + 1)) & 1 for i in range(4))
    read = contract_lucas_coefficient(
        (
            BooleanFactor((0, 1), values),
            BooleanFactor((0,), (-1, 1)),
            BooleanFactor((1,), (-1, 1)),
        ),
        (0, 1),
        prime=2,
        precision=3,
        max_work=20000,
        max_width=12,
    )
    count = read.value
    if not 0 <= count <= 4:
        raise ArithmeticError("Q19 birth support escaped its four sheets")
    return int(count < 4) | (2 * int(count > 0)), read.work, read.evaluations


@dataclass(frozen=True, slots=True)
class BirthRead:
    carry: int | None
    inspected: int
    compositions: int
    nodes: int
    coefficient_work: int
    evaluations: int


def read_initial_birth(
    owner: ReversePairQ19OutputOwner,
    source: ReversePairOutputOccurrence,
    q: int,
    max_inspections: int,
) -> BirthRead:
    """Authenticate and contract a clipped original pair interval.

    The existing logical probe limit is unchanged. A singleton backward
    response stays singleton under extension, so skip whole non-hitting
    blocks and descend only into the first hitting block.
    The search position is external to the action, not a countdown in it.
    """
    owner.validate_issued_occurrence(source)
    if (
        source is not owner.initial
        or owner.base != 10
        or len(owner.initial_digits) < 8
        or owner.initial_digits[0] + owner.initial_digits[-1] < 10
        or q != owner.initial_digits[1] + owner.initial_digits[-2]
    ):
        raise ValueError("Q19 birth action requires the bound original source")
    stop = min(len(owner.initial_digits) // 2 - 1, 2 + max_inspections)
    if stop <= 2:
        return BirthRead(None, 0, 0, 0, 0, 0)
    state = 10 * ((q + 1) // 10) + q % 10
    # 20 finite forward contexts, each with a four-sheet response. Reserve
    # explicit transient bytes, including graph traversal and local receiver.
    compositions = 0
    values: dict[int, bytes] = {}
    ledger = owner.ledger
    from number_compiler.resources.ledger import LedgerReservation

    with LedgerReservation(ledger, owner.scratch_owner) as scratch:
        scratch.reserve(nodes=1040, entries=64)
        # Both walkers share one private stack budget. Only scheduled frames
        # expire early. Each evaluated memo entry lives until this scope ends,
        # so its entry debit always increases the independent entry peak.
        frames = retained = peak = 0

        def acquire(count: int, entries: int = 0) -> None:
            nonlocal peak
            required = 8 * (frames + count) + 16 * (retained + entries)
            if required > peak or entries:
                scratch.reserve(nodes=max(0, required - peak), entries=entries)
                peak = max(peak, required)

        def schedule(count: int) -> None:
            nonlocal frames
            acquire(count)
            frames += count

        def unschedule(count: int) -> None:
            nonlocal frames
            if not 0 <= count <= frames:
                raise ArithmeticError("Q19 traversal frame underflow")
            frames -= count

        def evaluate(_node: int) -> None:
            nonlocal retained
            acquire(0, 1)
            retained += 1

        @lru_cache(maxsize=32)
        def join(left: bytes, right: bytes) -> bytes:
            nonlocal compositions
            if left == _IDENTITY:
                return right
            if right == _IDENTITY:
                return left
            compositions += 1
            return compose(left, right)

        def power(action: bytes, count: int) -> bytes:
            count = reduce_birth_power(count)
            result = _IDENTITY
            while count:
                if count & 1:
                    result = join(result, action)
                count >>= 1
                if count:
                    action = join(action, action)
            return result

        # Construct canonical actions only for subroots actually demanded by
        # the clipped first-hit fold. A hit in the first subtree must not
        # acquire the remaining original-source grammar. Memo entries are
        # spatial nodes of this authenticated arena, never hit offsets.
        def full_value(root: int) -> bytes:
            if root not in values:
                fold_slp_dag(
                    owner.arena,
                    root,
                    empty_value=_IDENTITY,
                    terminal_value=atom,
                    concatenate=join,
                    repeat=power,
                    memo=values,
                    on_evaluate=evaluate,
                    on_schedule=schedule,
                    on_unschedule=unschedule,
                )
            return values[root]

        action, end, found = first_hit_slp_interval(
            owner.arena,
            source.root,
            2,
            stop,
            identity=_IDENTITY,
            length=lambda i: owner.published_word_summary(i).symbols,
            full_value=full_value,
            compose=join,
            repeat=power,
            hit=lambda value: support(value, state) in (1, 2),
            on_schedule=schedule,
            on_unschedule=unschedule,
            known_value=lambda root: root in values,
        )
        if found != (support(action, state) in (1, 2)):
            raise ArithmeticError("Q19 first-hit action lost its support")
        exact, work, evaluations = cauchy_support(action, state)
        if exact != support(action, state):
            raise ArithmeticError("Q19 birth tensor disagrees with ordered action")
        join.cache_clear()
        return BirthRead(
            exact - 1 if exact in (1, 2) else None,
            end - 2,
            compositions,
            len(values),
            work,
            evaluations,
        )

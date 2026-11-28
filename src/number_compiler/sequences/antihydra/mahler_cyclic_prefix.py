"""Consume a source-admitted finite cyclic return in the exact future owner."""

from __future__ import annotations

from functools import lru_cache
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.word_period import primitive_period

from .mahler_transient_carry_sheet import repeat_defect, select_repeat_response

if TYPE_CHECKING:
    from .mahler_joint_future import MahlerJointFutureAction


@lru_cache(maxsize=272)
def _motif_prefixes(atom: int, correction: int) -> tuple[MahlerJointFutureAction, ...]:
    from .mahler_joint_future import MahlerJointFutureAction

    modulus = 1 << atom
    value = correction * pow(3**atom - modulus, -1, modulus) % modulus
    word: list[int] = []
    for _ in range(atom):
        word.append(1 - (value & 1))
        value = 3 * value >> 1
    period, _ = primitive_period(word)
    prefixes = [MahlerJointFutureAction()]
    for parity in word[:period]:
        prefixes.append(prefixes[-1].then(MahlerJointFutureAction.bit(parity)))
    return tuple(prefixes)


def issued_cyclic_prefix(source: int, length: int) -> MahlerJointFutureAction | None:
    if not source or length < 12:
        return None
    h = source + 1
    selected = select_repeat_response(h, length)
    if selected is None:
        return None
    atom, correction, _, _, _ = selected
    _, _, extent = repeat_defect(h, length, atom, correction)
    if extent < (length + 1) // 2:
        return None

    prefixes = _motif_prefixes(atom, correction)
    copies, tail = divmod(extent, len(prefixes) - 1)
    issued = prefixes[-1].power(copies, max_extent=length).then(prefixes[tail])
    if not issued.integer_admits(source):
        raise ArithmeticError("cyclic future lost its source certificate")
    return issued

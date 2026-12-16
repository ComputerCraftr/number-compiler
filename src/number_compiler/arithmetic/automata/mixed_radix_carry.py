"""Exact finite joint binary–quinary carry support."""

from dataclasses import dataclass
from functools import lru_cache
from threading import RLock

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

CARRY_FACTOR_WORK_LIMIT = 60_000
CARRY_FACTOR_WORKSPACE_WORDS = 8192


@dataclass(frozen=True, slots=True)
class CarrySupport:
    table: bytes
    work: int
    joint: tuple[int, ...]
    sheets: tuple[tuple[int, ...], tuple[int, ...]]
    direct_steps: int


_LOCK = RLock()


@lru_cache(maxsize=2)
def _direct_table(
    inverse: bool,
) -> tuple[bytes, tuple[int, ...], tuple[tuple[int, ...], tuple[int, ...]]]:
    # Index 5*h+r encodes the binary and quinary inlets in source order.
    atoms = [1 << (2 * r + h) for h in range(2) for r in range(5)]
    if inverse:
        transposed = [0] * 10
        for inlet, target in enumerate(atoms):
            transposed[target.bit_length() - 1] = 1 << inlet
        atoms = transposed
    sheets = [[0] * 32 for _ in range(2)]
    for h in range(2):
        for mask in range(1, 32):
            bit = mask & -mask
            sheets[h][mask] = (
                sheets[h][mask ^ bit] | atoms[5 * h + bit.bit_length() - 1]
            )
    table = bytearray(128)
    joint = [0] * 128
    for r_mask in range(32):
        a, b = sheets[0][r_mask], sheets[1][r_mask]
        for h_mask, support in enumerate((a, b, a | b), 1):
            at = 4 * r_mask + h_mask
            joint[at] = support
            q = int(bool(support & 31)) | (2 * int(bool(support >> 5)))
            table[at] = (q << 5) | ((support & 31) | (support >> 5))
    return bytes(table), tuple(joint), (tuple(sheets[0]), tuple(sheets[1]))


def compile_carry_support(max_work: int, *, inverse: bool = False) -> CarrySupport:
    """Return immutable supports with the existing source admission debit.

    `work` preserves the previous budget debit. `direct_steps` counts the
    finite table's inlet, sheet-union and projection operations on a cache miss.
    Cauchy evaluations and separators are zero for this direct construction.
    """
    if type(inverse) is not bool:
        raise TypeError("inverse carry chart must be Boolean")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("invalid carry factor work budget")
    legacy_debit = 4093 if inverse else 4083
    if max_work < legacy_debit:
        raise BlockContextBudgetExceeded("carry factor setup exceeds work budget")
    with _LOCK:
        before = _direct_table.cache_info().misses
        table, joint, sheets = _direct_table(inverse)
        built = _direct_table.cache_info().misses != before
    steps = (10 + 62 + 96 + (10 if inverse else 0)) if built else 0
    return CarrySupport(table, legacy_debit, joint, sheets, steps)

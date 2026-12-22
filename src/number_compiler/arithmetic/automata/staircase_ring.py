"""Bounded terminals of the checked ten-column staircase ring."""

from __future__ import annotations

from functools import lru_cache
from hashlib import sha256
from importlib.resources import files
from typing import NamedTuple

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as keys

# The independent finite validation checks the period, the first return,
# and the half-period anchor using whole-integer cyclic doubling. Only the
# anchor and the period are used here.
_STAIRCASE = bytes(range(10))
_PHYSICAL = tuple(reversed(_STAIRCASE))
_PERIOD = 39_591_935
_MAX_SHEETS = 64
# The inverse 64-sheet response of the fixed staircase source is independently
# checked against the cyclic arithmetic specification. It is a source action,
# not a receiving occurrence or a phase discovered from a physical row.
_INVERSE_CHECKPOINT = bytes((2, 9, 0, 7, 5, 1, 3, 5, 2, 2))


class StaircaseSource(NamedTuple):
    """An authenticated rotation of the reflected staircase in a physical cone."""

    phase: int
    rotation: int


def _forward(word: bytes) -> bytes:
    # C K R M2. A cyclic carry into i is the threshold at i-1.
    reflected_complement = bytes(
        9 - (2 * word[i] % 10 + (word[i - 1] >= 5)) for i in range(9, -1, -1)
    )
    return reflected_complement[-1:] + reflected_complement[:-1]


def _backward(word: bytes) -> bytes:
    unrotated = word[1:] + word[:1]
    doubled = bytes(9 - digit for digit in reversed(unrotated))
    return bytes(
        digit // 2 + 5 * (doubled[(i + 1) % 10] % 2) for i, digit in enumerate(doubled)
    )


_CHECKPOINT_SPACING = 4000
_CHECKPOINT_DIGEST = "4c1ee5eb21710184fb143cb88a775d7a078394d6350ff930f2611987bc244416"
_CHECKPOINT_COUNT = _PERIOD // _CHECKPOINT_SPACING + 2
CHECKPOINT_BYTES = 5 * _CHECKPOINT_COUNT


@lru_cache(maxsize=1)
def checkpoint_data() -> bytes | None:
    """Load the bounded fixed-orbit table; never accept partial or changed data."""
    try:
        resource = files("number_compiler").joinpath(
            "kernels/staircase_ring_checkpoints_v1.bin"
        )
        with resource.open("rb") as stream:
            data = stream.read(CHECKPOINT_BYTES + 1)
    except (OSError, ModuleNotFoundError):
        return None
    if len(data) != CHECKPOINT_BYTES or sha256(data).hexdigest() != _CHECKPOINT_DIGEST:
        return None
    if data[:5] != bytes.fromhex("0123456789") or data[-5:] != bytes.fromhex(
        "9012345678"
    ):
        return None
    return data


def cyclic_single_tick(word: bytes, tick: int, *, inverse: bool) -> bytes:
    """Phase-tagged cyclic doubling or its exact inverse."""
    direction = -1 if tick % 2 == 0 else 1
    if inverse:
        return bytes(
            word[i] // 2 + 5 * (word[(i - direction) % 10] % 2) for i in range(10)
        )
    return bytes(
        (2 * word[i] + (word[(i + direction) % 10] >= 5)) % 10 for i in range(10)
    )


def _half_symmetry(word: bytes) -> bytes:
    # The supplied S8 chart has a one-column rotated origin. In this owner's
    # physical coordinates its conjugate is S0, which swaps the pass phase.
    return bytes(9 - word[(-i) % 10] for i in range(10))


def checkpoint_terminal(
    physical_ticks: int, ledger: ResourceLedger | None = None
) -> bytes | None:
    """Fixed orbit lookup, at most 2000 exact phase-tagged local ticks."""
    if type(physical_ticks) is not int or physical_ticks < 0:
        raise ValueError("physical ticks must be a nonnegative integer")
    data = checkpoint_data()
    if data is None:
        return None
    phase = physical_ticks % (2 * _PERIOD)
    half = phase >= _PERIOD
    if half:
        phase -= _PERIOD
    low = phase // _CHECKPOINT_SPACING * _CHECKPOINT_SPACING
    high = min(low + _CHECKPOINT_SPACING, _PERIOD)
    anchor = low if phase - low <= high - phase else high
    index = (
        anchor // _CHECKPOINT_SPACING if anchor != _PERIOD else _CHECKPOINT_COUNT - 1
    )
    packed = data[index * 5 : index * 5 + 5]
    word = bytes(part for byte in packed for part in (byte >> 4, byte & 15))
    if any(digit > 9 for digit in word):
        return None
    if anchor <= phase:
        for tick in range(anchor, phase):
            word = cyclic_single_tick(word, tick, inverse=False)
    else:
        for tick in range(anchor - 1, phase - 1, -1):
            word = cyclic_single_tick(word, tick, inverse=True)
    if half:
        word = _half_symmetry(word)
    if ledger is not None:
        ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_CHECKPOINT_HITS)
        ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_LOCAL_SHEETS, abs(anchor - phase))
    return word


def bounded_ring_terminal(
    pairs: int,
    ledger: ResourceLedger | None = None,
    *,
    inverse_checkpoint: bool = False,
) -> bytes | None:
    """Read a two-sheet terminal through the bounded signed power of S.

    With F the two-sheet map, S² = F by reversal/rotation and complement
    equivariance. The checked anchor S(x₀) = F^((P+1)/2)(x₀) extends along
    this orbit because S commutes with F. Thus F^t(x₀) = S^(2t mod P)(x₀).
    """
    remainder = (2 * pairs) % _PERIOD
    signed = remainder if remainder <= _PERIOD // 2 else remainder - _PERIOD
    word = _STAIRCASE
    from_checkpoint = False
    if signed < -_MAX_SHEETS and inverse_checkpoint:
        signed += _MAX_SHEETS
        word = _INVERSE_CHECKPOINT
        from_checkpoint = True
    if abs(signed) > _MAX_SHEETS:
        # Five-reversal uses inverse powers. Normalize those signed powers at
        # this boundary; the physical-tick decoder itself remains nonnegative.
        return checkpoint_terminal((2 * pairs) % (2 * _PERIOD), ledger)
    advance = _forward if signed >= 0 else _backward
    for _ in range(abs(signed)):
        word = advance(word)
    if ledger is not None:
        if from_checkpoint:
            ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_CHECKPOINT_HITS)
        if signed:
            ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_LOCAL_SHEETS, abs(signed))
    return word


def admit_staircase_slice(
    digits: bytes | tuple[int, ...],
    begin: int,
    end: int,
    phase: int,
    ledger: ResourceLedger,
) -> StaircaseSource | None:
    """Check a complete periodic source strip between authenticated caps."""
    if begin < 0 or end > len(digits) or end - begin < 10:
        return None
    rotation = 9 - digits[begin]
    motif = _PHYSICAL[rotation:] + _PHYSICAL[:rotation]
    if tuple(digits[begin : begin + 10]) != motif:
        return None
    for i in range(begin + 10, end):
        if digits[i] != motif[(i - begin) % 10]:
            ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_SOURCE_DIGITS, i - begin + 1)
            return None
    ledger.bump(keys.REFLECTED_STRIP_STAIRCASE_SOURCE_DIGITS, end - begin)
    return StaircaseSource(phase, rotation)


def staircase_band(
    source: StaircaseSource,
    pairs: int,
    raw_start: int,
    count: int,
    ledger: ResourceLedger,
) -> tuple[int, ...] | None:
    word = bounded_ring_terminal(pairs, ledger)
    if word is None:
        return None
    # Physical 2rev10 multiplies after reversing. Its centered stencil acts
    # on reversed ring words, and the padded G chart shifts by pairs.
    physical = word[::-1]
    first = raw_start - pairs - 4 + source.rotation
    return tuple(physical[(first + j) % 10] for j in range(count))

"""Source-owned finite Hasse moments of settled pow5 decimal faces."""

from __future__ import annotations

from math import comb
from typing import TypedDict

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.kernels import native_continuant_module

_MODULUS = 65_537
_MAX_BYTES = 8 * 1024 * 1024
_DIRECT_BYTES = 32768
_ENGINE_BYTES = 4096


class Pow5FacePacket(TypedDict):
    """Exact finite moments and their bounded work receipt."""

    moments: tuple[tuple[int, ...], ...]
    work_units: int
    workspace_bytes: int
    method: str
    split_bits: int


def _range_count(k: int, target: int) -> int:
    """Match the native receiver's merged half-open digit intervals."""
    if k >= 7:
        return 50 if target == -1 else 2
    modulus = 1 << k
    count = 0
    previous_face = -1
    previous_high = -1
    for digit in range(100):
        face = 5 * (digit // 20) + (digit % 10) // 2
        if target >= 0 and face != target:
            continue
        low = (digit * modulus + 99) // 100
        high = ((digit + 1) * modulus + 99) // 100
        if low == high:
            continue
        if previous_face != face or previous_high != low:
            count += 1
        previous_face, previous_high = face, high
    return count


def _select_native(
    k: int, s: int, target: int, available_work: int, available_bytes: int
) -> tuple[int, int]:
    """Choose a bounded additive split or the source-bound inverse action."""
    inverse_m = max(0, (k + 1) // 2 - s)
    if k - s > 32:
        return 2, inverse_m
    ranges = _range_count(k, target)
    passes = (k - s + 9) // 10
    best: tuple[int, int] | None = None
    for m in range(max(0, k - 2 * s), k - s + 1):
        size = 1 << m
        # Native Point and Jet contain 8 and 28 bytes respectively.
        workspace = max(36 * size + 28, 16 * size + 4096) + _ENGINE_BYTES
        work = (
            2 * size
            + passes * (2 * size + 1024)
            + (1 << (k - s - m)) * (1 + 8 * ranges)
        )
        if workspace <= available_bytes and work <= available_work:
            candidate = (work, m)
            if best is None or candidate < best:
                best = candidate
    return (1, best[1]) if best is not None else (2, inverse_m)


def pow5_faces(
    k: int,
    s: int,
    seed: int,
    target: int,
    *,
    max_work: int,
    max_bytes: int,
) -> Pow5FacePacket:
    """Return ordered-index Hasse moments of the requested decimal faces.

    The finite source is the orbit of 5**(seed-k) modulo 2**k. A face
    is 5*(digit//20)+(digit%10)//2. Moments have orders zero through six.
    """
    require_integer(k, "cut", 3, 52)
    require_integer(s, "stride exponent", 2, k - 1)
    require_integer(seed, "source exponent", k)
    require_integer(target, "face", -1, 24)
    require_integer(max_work, "maximum work", 0, 1_000_000)
    require_integer(max_bytes, "maximum bytes", 0, _MAX_BYTES)
    if seed.bit_length() > 4096:
        raise ValueError("source exponent exceeds its bit budget")
    period = 1 << (k - s)
    reduced_seed = k + ((seed - k) % (1 << (k - 2)))
    module = native_continuant_module()
    native = getattr(module, "pow5_faces", None)
    # Tiny periods avoid native allocation and setup. The portable path also
    # serves installations without the optional extension.
    direct_work = seed.bit_length() + 14 * period + 7 * (25 if target == -1 else 1)
    if (
        not callable(native)
        or period <= 16
        or (direct_work <= max_work and (max_bytes < 65536 or max_work < 4096))
    ):
        work = direct_work
        if work > max_work or _DIRECT_BYTES > max_bytes:
            raise BlockContextBudgetExceeded("pow5 face contraction exceeds its budget")
        modulus = 1 << k
        q = pow(5, reduced_seed - k, modulus)
        step = pow(5, 1 << (s - 2), modulus)
        rows = [[0] * 7 for _ in range(25 if target == -1 else 1)]
        weights = [1, 0, 0, 0, 0, 0, 0]
        for _ in range(period):
            digit = 100 * q // modulus
            face = 5 * (digit // 20) + (digit % 10) // 2
            if target == -1 or face == target:
                row = rows[face if target == -1 else 0]
                for j in range(7):
                    row[j] = (row[j] + weights[j]) % _MODULUS
            for j in range(6, 0, -1):
                weights[j] = (weights[j] + weights[j - 1]) % _MODULUS
            q = q * step % modulus
        moments = tuple(tuple(row) for row in rows)
        m = 0
        method = "portable-direct"
        used_bytes = _DIRECT_BYTES
    else:
        source_work = seed.bit_length() + 100
        if source_work >= max_work:
            raise BlockContextBudgetExceeded("pow5 face source exceeds its work budget")
        overhead_bytes = _DIRECT_BYTES
        if max_bytes < overhead_bytes + _ENGINE_BYTES:
            raise BlockContextBudgetExceeded(
                "pow5 face receipt exceeds its workspace budget"
            )
        mode, m = _select_native(
            k, s, target, max_work - source_work, max_bytes - overhead_bytes
        )
        try:
            result = native(
                k,
                s,
                reduced_seed,
                target,
                mode,
                m,
                max_work - source_work,
                max_bytes - overhead_bytes,
            )
        except ValueError as error:
            if "budget" in str(error).lower():
                raise BlockContextBudgetExceeded(str(error)) from error
            raise
        if not is_exact_integer_tuple(result) or len(result) != 177:
            raise ArithmeticError("invalid native pow5 face receipt")
        values = result[:175]
        work, used_bytes = result[175] + source_work, result[176] + overhead_bytes
        if (
            any(not 0 <= value < _MODULUS for value in values)
            or not 0 <= work <= max_work
            or not 0 <= used_bytes <= max_bytes
        ):
            raise ArithmeticError("native pow5 face receipt exceeds its bounds")
        if target != -1 and any(
            values[7 * face + j]
            for face in range(25)
            if face != target
            for j in range(7)
        ):
            raise ArithmeticError("native pow5 face receipt contains a foreign face")
        selected = range(25) if target == -1 else (target,)
        moments = tuple(tuple(values[7 * face : 7 * face + 7]) for face in selected)
        method = "native-additive" if mode == 1 else "native-inverted"
    if target == -1:
        for j in range(7):
            if (
                sum(row[j] for row in moments) % _MODULUS
                != comb(period, j + 1) % _MODULUS
            ):
                raise ArithmeticError("pow5 face moments lost an orbit contribution")
    return {
        "moments": moments,
        "work_units": work,
        "workspace_bytes": used_bytes,
        "method": method,
        "split_bits": m,
    }

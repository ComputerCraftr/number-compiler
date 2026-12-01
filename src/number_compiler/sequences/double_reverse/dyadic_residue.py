"""Source-closed affine residues for the seed-1 decimal double reversal."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from number_compiler.arithmetic.fields.dyadic_readout import DyadicReadout
from number_compiler.arithmetic.fields.radix import (
    digits_lsd,
    reverse_decimal_and_width,
    value_from_lsd_digits,
)

_ENTRY = 240
_BLOCK_PERIOD = 12
_SOURCE_END = _ENTRY + 4 * _BLOCK_PERIOD + 1
_SUFFIX = 21
_BITS = 18
_ACTION = DyadicReadout(160)
_STATE_COUNTS = (78, 38, 63, 46)
_ADMISSION_BITS = 480


_DOUBLE_DIGIT = bytes(2 * digit % 10 for digit in range(10)) + bytes(246)
_THRESHOLD = bytes(int(digit >= 5) for digit in range(10)) + bytes(246)


def _add_carry(even_digits: bytes, carries: bytes) -> bytes:
    # Every byte in the first word is even and each carry is zero or one.
    combined = int.from_bytes(even_digits) | int.from_bytes(carries)
    return combined.to_bytes(len(even_digits))


def two_tick_aperture(source: bytes, quiet: int, width: int) -> bytes:
    """Apply the two reflected digit sweeps on the retained low aperture."""
    first = _add_carry(
        bytes(2) + source.translate(_DOUBLE_DIGIT),
        bytes(1) + source.translate(_THRESHOLD) + bytes(1),
    )
    return _add_carry(
        first[quiet + 1 : quiet + 1 + width].translate(_DOUBLE_DIGIT),
        first[quiet : quiet + width].translate(_THRESHOLD),
    )


def _carry_digits(source: bytes, second: bytes, quiet: int) -> bytes:
    return _add_carry(
        source.translate(_HIGH_CARRY),
        second[quiet : quiet + len(source)].translate(_THRESHOLD),
    )


_HIGH_CARRY = bytes(4 * int(digit >= 5) for digit in range(10)) + bytes(246)


def _phase_guard(source: bytes, quiet: int) -> bool:
    return 0 < source[0] and (source[0] < 5) == quiet


@dataclass(frozen=True, slots=True)
class _SeedOneCorrections:
    """Source-issued low correction words, indexed by periodic phase."""

    phases: tuple[tuple[bytes, ...], ...]
    states: int
    edges: int


class _InvalidSeedOneCertificate(ValueError):
    """The finite source admission could not be revalidated."""


@lru_cache(maxsize=1)
def _admit_seed_one() -> _SeedOneCorrections:
    # This bounded prefix anchors the four phase entries and every reference
    # correction. It is independent of the requested endpoint.
    source = 1
    rows: list[bytes] = []
    peak_bits = 1
    for tick in range(_SOURCE_END + 1):
        peak_bits = max(peak_bits, source.bit_length())
        if tick >= _ENTRY:
            rows.append(bytes(digits_lsd(source, 10))[: _SUFFIX + 1])
        if tick < _SOURCE_END:
            source = 2 * reverse_decimal_and_width(source)[0]
    phases: list[tuple[bytes, ...]] = []
    edges = 0
    for phase, expected_states in enumerate(_STATE_COUNTS):
        entry = rows[phase][:_SUFFIX]
        quiet = int(entry[0] < 5)
        second_quiet = 1 - quiet
        reference = tuple(
            _carry_digits(rows[tick][:_SUFFIX], rows[tick + 2], second_quiet)
            for tick in range(phase, 4 * _BLOCK_PERIOD, 4)
        )
        mask = (1 << (_BITS - 1)) - 1
        correction_residues = tuple(
            value_from_lsd_digits(word, 10) & mask for word in reference
        )
        queue = deque([(0, entry)])
        visited = set(queue)
        while queue:
            block, suffix = queue.popleft()
            if len(suffix) != _SUFFIX or not _phase_guard(suffix, quiet):
                raise _InvalidSeedOneCertificate(
                    "invalid double-reverse entry or phase"
                )
            for exterior in range(10):
                edges += 1
                middle = two_tick_aperture(
                    suffix + bytes([exterior]), quiet, _SUFFIX + second_quiet
                )
                if not _phase_guard(middle, second_quiet):
                    raise _InvalidSeedOneCertificate(
                        "invalid double-reverse paired phase"
                    )
                if (
                    value_from_lsd_digits(
                        _carry_digits(suffix, middle, second_quiet)[: _BITS - 1], 10
                    )
                    & mask
                    != correction_residues[block]
                ):
                    raise _InvalidSeedOneCertificate(
                        "double-reverse correction is not closed"
                    )
                successor = (
                    (block + 1) % _BLOCK_PERIOD,
                    two_tick_aperture(middle, second_quiet, _SUFFIX),
                )
                if successor not in visited:
                    if len(visited) >= expected_states:
                        raise _InvalidSeedOneCertificate(
                            "double-reverse suffix graph exceeds its certificate"
                        )
                    visited.add(successor)
                    queue.append(successor)
        if len(visited) != expected_states:
            raise _InvalidSeedOneCertificate("double-reverse suffix graph changed")
        phases.append(reference)
    if peak_bits != _ADMISSION_BITS:
        raise _InvalidSeedOneCertificate("double-reverse entry bit bound changed")
    return _SeedOneCorrections(tuple(phases), sum(_STATE_COUNTS), edges)


def _cold_native_endpoint_is_faster(generation: int) -> bool:
    import os
    import platform
    import sys

    from number_compiler.kernels import (
        REFLECTED_ROOT_MIN_TICKS,
        REFLECTED_ROOT_X86_MAX_TICKS,
        reflected_multiply_module,
    )

    if (
        not REFLECTED_ROOT_MIN_TICKS <= generation <= REFLECTED_ROOT_X86_MAX_TICKS
        or sys.platform != "linux"
        or platform.machine().lower() not in ("x86_64", "amd64")
        or os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1"
    ):
        return False
    return reflected_multiply_module() is not None


def seed_one_dyadic_residue(
    seed: int,
    generation: int,
    bits: int,
    *,
    max_steps: int,
    max_state_bits: int,
    prefer_native_on_cold_request: bool = False,
) -> dict[str, int] | None:
    """Read an admitted correction suffix without evolving the endpoint."""
    if (
        seed != 1
        or not 1 <= bits <= _BITS
        or max_steps < _SOURCE_END
        or generation <= _SOURCE_END
        or max_state_bits < _ADMISSION_BITS
    ):
        return None
    # On x86 with the reflected kernel, cold source admission costs more
    # than the bounded native endpoint. A warm admission wins on either path.
    if (
        prefer_native_on_cold_request
        and not _admit_seed_one.cache_info().currsize
        and generation <= max_steps
        and max_state_bits >= 4096
        and _cold_native_endpoint_is_faster(generation)
    ):
        return None
    # The physical state budget bounds the finite admission prefix.
    try:
        admitted = _admit_seed_one()
    except _InvalidSeedOneCertificate:
        return None
    phase, block = (generation - _ENTRY) % 4, (generation - _ENTRY) // 4
    requested = bits
    demands: list[tuple[int, int]] = []
    while requested:
        block -= 1
        demands.append((block % _BLOCK_PERIOD, requested))
        requested = _ACTION.input_bits(requested)

    value = 0
    known = 0
    for block, demand in reversed(demands):
        carry = admitted.phases[phase][block][: demand - 1]
        correction = -198 * value_from_lsd_digits(carry, 10)
        value = _ACTION.apply(
            value,
            correction,
            output_bits=demand,
            input_bits=known,
            correction_bits=demand,
        )
        known = demand
    return {
        "residue": value,
        "correction_actions": len(demands),
        "correction_digits": sum(demand - 1 for _, demand in demands),
        "admission_states": admitted.states,
        "admission_edges": admitted.edges,
    }

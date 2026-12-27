"""Opt-in native open pairs on finite, independently checked source windows."""

import sys
from collections.abc import Callable
from typing import cast

from number_compiler.kernels import reflected_multiply_module

OpenHAction = Callable[[bytes, int, int, bool], object]
CheckedRadixAction = Callable[[int, int, int, int], object]
PiRadixAction = Callable[[int, int, int, int, int], object]
RealRadixAction = Callable[[int, int, int, int, int, int, int, int, int], object]

_RADIX_DIGITS = bytes.maketrans(
    bytes(range(36)), b"0123456789abcdefghijklmnopqrstuvwxyz"
)


def _zero_frontier_certificate(radix: int, multiplier: int) -> bool:
    """Prove the two-pair zero-frontier law for a sufficient radix class.

    Write radix = multiplier * q. From the canonical cell expression,
    T(d) = H(0, 0, d) = multiplier * (d mod q) div q. If multiplier <= q
    and multiplier * (multiplier - 1) < q, T(d) < multiplier and T²(d)=0.
    If multiplier = k*q + 1 with q dividing k, T(d)=k*(d mod q), again
    divisible by q. The q=1 case is identically zero. These are sufficient
    checks; other radices retain the ordinary independent checker.
    """
    if (
        type(radix) is not int
        or type(multiplier) is not int
        or not 2 <= radix <= 256
        or not 1 <= multiplier <= radix
        or radix % multiplier
    ):
        return False
    q = radix // multiplier
    if q == 1:
        return True
    if multiplier <= q and multiplier * (multiplier - 1) < q:
        return True
    k, remainder = divmod(multiplier, q)
    return remainder == 1 and k % q == 0


def _compact_window(
    encoded: int, radix: int, width: int, pairs: int, packed: bool
) -> bool:
    return (
        not packed
        and pairs > 1
        and width >= 32
        and encoded.bit_length() <= (width - 3) * (radix.bit_length() - 1)
    )


def resolve_open_h_pair() -> OpenHAction | None:
    """Resolve a local kernel only; it issues no source or seam authority."""
    action = getattr(reflected_multiply_module(), "open_even_h_pair", None)
    return cast(OpenHAction, action) if callable(action) else None


def resolve_checked_radix_window() -> CheckedRadixAction | None:
    """Resolve the optional window kernel; source authority stays with Python."""
    action = getattr(reflected_multiply_module(), "checked_radix_window", None)
    return cast(CheckedRadixAction, action) if callable(action) else None


def resolve_pi_radix_window() -> PiRadixAction | None:
    """Resolve the native pi issuer; Python remains the source authority."""
    action = getattr(reflected_multiply_module(), "pi_radix_window", None)
    return cast(PiRadixAction, action) if callable(action) else None


def resolve_real_or_checked_window(
    *, allow_real: bool
) -> tuple[RealRadixAction | None, CheckedRadixAction | None]:
    """Resolve one backend for the real issuer and its existing fallback."""
    module = reflected_multiply_module()
    if allow_real:
        real = getattr(module, "certified_real_radix_window", None)
        if callable(real):
            return cast(RealRadixAction, real), None
    checked = getattr(module, "checked_radix_window", None)
    return None, cast(CheckedRadixAction, checked) if callable(checked) else None


def checked_pi_radix_window(
    offset: int,
    radix: int,
    exponent: int,
    multiplier: int,
    width: int,
    encoded: int,
    source_cost: int,
    action: PiRadixAction,
    temporal_pairs: int = 1,
    *,
    packed_check: bool = False,
    reserve_certificate: Callable[[int], bool] | None = None,
) -> tuple[int, ...] | None:
    """Check a native pi proposal against an independent certified floor."""
    compact = _compact_window(encoded, radix, width, temporal_pairs, packed_check)
    packet = (
        action(offset, radix, exponent, multiplier, width)
        if temporal_pairs == 1
        else cast(Callable[..., object], action)(
            offset, radix, exponent, multiplier, width, temporal_pairs, True
        )
        if compact
        else cast(Callable[..., object], action)(
            offset, radix, exponent, multiplier, width, temporal_pairs
        )
    )
    return _checked_source_packet(
        packet,
        encoded,
        radix,
        multiplier,
        width,
        source_cost,
        temporal_pairs,
        packed_check,
        "pi",
        reserve_certificate,
    )


def real_source_work_bound(kind: int, radix: int, exponent: int) -> int:
    """Bound native limb work before an optional shared real-source call."""
    if kind == 0:
        # A 192-bit source cannot reach order 46: 2 * 46! >= 2**192.
        # The bound includes both the narrow division path and a possible
        # attempted product followed by overflow-free radix digit division.
        stages = 46
        divisors = stages * (stages - 1) // 2
        operations = exponent + 2 + stages * (exponent * (4 + 2 * radix) + stages + 9)
        return 6 * (divisors + exponent) + 3 * operations + 12 * stages
    if kind == 1:
        # Root digit trials are bounded by the radix; include three-limb
        # scale/decode work and the four-trial integer anchor.
        return 8 * exponent + 6 * radix * exponent + 9 * (exponent + 1) + 16
    raise ValueError("unsupported real source kind")


def checked_real_radix_window(
    kind: int,
    a: int,
    c: int,
    d: int,
    radix: int,
    exponent: int,
    multiplier: int,
    width: int,
    encoded: int,
    source_cost: int,
    action: RealRadixAction,
    temporal_pairs: int = 1,
    *,
    packed_check: bool = False,
    reserve_certificate: Callable[[int], bool] | None = None,
) -> tuple[int, ...] | None:
    """Check a shared native real proposal against its independently issued floor."""
    compact = _compact_window(encoded, radix, width, temporal_pairs, packed_check)
    packet = (
        cast(Callable[..., object], action)(
            kind, a, c, d, radix, exponent, multiplier, width, temporal_pairs, True
        )
        if compact
        else action(kind, a, c, d, radix, exponent, multiplier, width, temporal_pairs)
    )
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid native real window response")
    fields = cast(tuple[object, ...], packet)
    if len(fields) != 15:
        raise ValueError("invalid native real window response")
    refinements, steps, trials, operations, anchors = fields[10:]
    if (
        type(refinements) is not int
        or refinements != 1
        or type(steps) is not int
        or type(trials) is not int
        or type(operations) is not int
        or type(anchors) is not int
        or (
            kind == 0
            and not (
                2 <= steps <= 64
                and trials == 0
                and 1 <= operations <= 100_000
                and anchors == 0
            )
        )
        or (
            kind == 1
            and not (
                steps == exponent
                and steps <= trials <= radix * steps
                and operations == 8 * steps + 6 * trials
                and anchors == 4
            )
        )
        or kind not in (0, 1)
    ):
        raise ValueError("invalid native real source accounting")
    chunks = fields[9]
    if type(chunks) is not int:
        raise ValueError("invalid native real source accounting")
    actual_work = (
        chunks + 3 * operations + 12 * steps
        if kind == 0
        else chunks + operations + 3 * (exponent + 1) + anchors
    )
    if actual_work > real_source_work_bound(kind, radix, exponent):
        raise ValueError("invalid native real source accounting")
    return _checked_source_packet(
        fields[:10],
        encoded,
        radix,
        multiplier,
        width,
        source_cost,
        temporal_pairs,
        packed_check,
        "real",
        reserve_certificate,
    )


def _checked_source_packet(
    packet: object,
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    source_cost: int,
    temporal_pairs: int,
    packed_check: bool,
    label: str,
    reserve_certificate: Callable[[int], bool] | None,
) -> tuple[int, ...] | None:
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError(f"invalid native {label} window response")
    fields = cast(tuple[object, ...], packet)
    if len(fields) != 10:
        raise ValueError(f"invalid native {label} window response")
    cost, divisions, chunks = fields[7:]
    if (
        type(cost) is not int
        or cost != source_cost
        or type(divisions) is not int
        or not 1 <= divisions <= 10000
        or type(chunks) is not int
        or chunks != 6 * divisions
    ):
        raise ValueError(f"invalid native {label} source work")
    return _check_window(
        encoded,
        radix,
        multiplier,
        width,
        fields[:7],
        0 if sys.version_info >= (3, 13) else 1,
        temporal_pairs,
        packed_check,
        reserve_certificate,
    )


def checked_radix_window(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    action: CheckedRadixAction,
    temporal_pairs: int = 1,
    *,
    packed_check: bool = False,
    reserve_certificate: Callable[[int], bool] | None = None,
) -> tuple[int, ...] | None:
    """Check the native digit decomposition of an already certified floor."""
    compact = _compact_window(encoded, radix, width, temporal_pairs, packed_check)
    # A distinct optional entry is used only after the independent certificate
    # has been funded. Older native modules retain their original entry.
    periodic_action = None
    prepaid = False
    if (
        compact
        and temporal_pairs >= 2
        and reserve_certificate is not None
        and temporal_pairs * (radix.bit_length() - 1) < encoded.bit_length()
        and encoded.bit_length()
        <= (width - temporal_pairs - 1) * (radix.bit_length() - 1)
    ):
        module = getattr(action, "__self__", None)
        proposed = getattr(module, "checked_periodic_radix_window", None)
        if (
            getattr(module, "checked_radix_window", None) is action
            and callable(proposed)
            and reserve_certificate(64 * radix + 4 * width)
        ):
            periodic_action = cast(CheckedRadixAction, proposed)
            prepaid = True
    packet = (
        cast(Callable[..., object], periodic_action)(
            encoded, radix, multiplier, width, temporal_pairs, True
        )
        if periodic_action is not None
        else action(encoded, radix, multiplier, width)
        if temporal_pairs == 1
        else cast(Callable[..., object], action)(
            encoded, radix, multiplier, width, temporal_pairs, True
        )
        if compact
        else cast(Callable[..., object], action)(
            encoded, radix, multiplier, width, temporal_pairs
        )
    )
    if packet is None:
        return None
    if type(packet) is not tuple:
        raise ValueError("invalid checked radix window packet")
    return _check_window(
        encoded,
        radix,
        multiplier,
        width,
        cast(tuple[object, ...], packet),
        0 if sys.version_info >= (3, 13) else 2,
        temporal_pairs,
        packed_check,
        reserve_certificate,
        prepaid,
    )


def _check_window(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    fields: tuple[object, ...],
    expected_transfers: int,
    temporal_pairs: int,
    packed_check: bool = False,
    reserve_certificate: Callable[[int], bool] | None = None,
    prepaid_period: bool = False,
) -> tuple[int, ...]:
    if len(fields) != (13 if prepaid_period else 7):
        raise ValueError("invalid checked radix window response")
    digits, quotient, output, divisions, chunks, pairs, transfers = fields[:7]
    if (
        type(digits) is not bytes
        or len(digits) != width
        or type(quotient) is not int
        or quotient < 0
        or quotient > encoded
        or type(output) is not bytes
        or len(output) != width - 2 * temporal_pairs
        or type(divisions) is not int
        or divisions != width
        or type(chunks) is not int
        or chunks != 6 * width
        or type(pairs) is not int
        or type(transfers) is not int
        or transfers != expected_transfers
        or any(d >= radix for d in output)
    ):
        raise ValueError("invalid checked radix window response")
    # Zero is a valid digit in every admitted radix. Strip only exact zeros
    # before checking the suffix, so long bounded-source padding stays in C.
    significant = digits.lstrip(b"\0")
    full_pairs = (
        temporal_pairs * ((width - 1) // 2) - temporal_pairs * (temporal_pairs - 1) // 2
    )
    compact = _compact_window(encoded, radix, width, temporal_pairs, packed_check)
    prefix = width - len(significant)
    compact_steps = min(temporal_pairs, prefix // 2) if compact else 0
    expected_pairs = (
        full_pairs
        - compact_steps * ((width - 1) // 2)
        + compact_steps * (compact_steps - 1) // 2
        + compact_steps * ((width - prefix + 1) // 2)
    )
    if (not significant and digits and radix <= 0) or any(
        d >= radix for d in significant
    ):
        raise ValueError("invalid checked radix window response")
    bits = encoded.bit_length()
    if 2 <= radix <= 36 and (
        len(significant) > bits
        or (quotient and width * (radix.bit_length() - 1) >= bits)
    ):
        raise ValueError("checked radix window source mismatch")
    if len(significant) > 640 or not 2 <= radix <= 36:
        # The interpreter's configurable decimal conversion cap can be as low
        # as 640 digits. Keep the original bounded recurrence above that size.
        value = quotient
        for digit in digits:
            value = value * radix + digit
            if value > encoded:
                raise ValueError("checked radix window source mismatch")
    else:
        value = int(significant.translate(_RADIX_DIGITS), radix) if significant else 0
        if quotient:
            value += quotient * radix**width
    if value != encoded:
        raise ValueError("checked radix window source mismatch")
    if prepaid_period:
        prefix_scans, period_scans, checks, skipped, compositions, cropped = fields[7:]
        if any(type(item) is not int for item in fields[7:]):
            raise ValueError("invalid native periodic H accounting")
        length = len(significant)
        qualifies = (
            temporal_pairs >= 2
            and length >= 2
            and temporal_pairs < length
            and prefix > temporal_pairs
        )
        expected_prefix_scans = prefix + int(prefix < width)
        expected_period_scans = length - 2 if qualifies else 0
        periodic = qualifies and significant[2:] == significant[:-2]
        expected_checks = 4 if periodic else 0
        predicted = None
        if qualifies:
            from .periodic_h_response import two_phase_response

            predicted = two_phase_response(
                significant, prefix, temporal_pairs, radix, multiplier
            )
        expected_skipped = temporal_pairs if predicted is not None else 0
        expected_compositions = int(predicted is not None)
        expected_cropped = expected_skipped
        if (
            prefix_scans != expected_prefix_scans
            or period_scans != expected_period_scans
            or checks != expected_checks
            or skipped != expected_skipped
            or compositions != expected_compositions
            or cropped != expected_cropped
            or pairs
            != (
                expected_checks
                if predicted is not None
                else expected_pairs + expected_checks
            )
        ):
            raise ValueError("invalid native periodic H accounting")
        if predicted is not None:
            if output != predicted:
                raise ValueError("checked radix window action mismatch")
            return tuple(output)
    elif pairs != expected_pairs:
        raise ValueError("invalid checked radix window response")
    # Each significant source digit needs two pairs to become zero, with
    # two zero padding cells consumed per pair. Check the unary frontier law
    # against every radix digit; charge both cell visits even on a cache hit.
    suffix_width = len(significant)
    if (
        (radix, multiplier) != (6, 3)
        and temporal_pairs >= 2 * suffix_width
        and width - suffix_width >= 4 * suffix_width
        and reserve_certificate is not None
        and reserve_certificate(64 * radix)
        and _zero_frontier_certificate(radix, multiplier)
    ):
        if any(output):
            raise ValueError("checked radix window action mismatch")
        return tuple(output)
    # A bounded source-issued two-phase suffix may carry a nonzero ordered
    # response. Its first cell and both interior phases must compose exactly.
    if (
        not prepaid_period
        and 0 < temporal_pairs < len(significant)
        and len(significant) >= 2
        and prefix > temporal_pairs
        and reserve_certificate is not None
        and reserve_certificate(64 * radix + 4 * width)
    ):
        from .periodic_h_response import two_phase_response

        predicted = two_phase_response(
            significant, prefix, temporal_pairs, radix, multiplier
        )
        if predicted is not None:
            if output != predicted:
                raise ValueError("checked radix window action mismatch")
            return tuple(output)
    if packed_check:
        if (radix, multiplier) == (10, 2):
            if temporal_pairs < 2:
                raise ValueError("packed check requires a decimal two-reversal halo")
            from .temporal_packed_diagonal import packed_diagonal_middle

            checked_word = packed_diagonal_middle(
                _pack_decimal_nibbles(digits), temporal_pairs, source_width=width
            )
            matches = checked_word == _pack_decimal_nibbles(output)
        else:
            from .packed_radix_window import packed_radix_window

            matches = output == packed_radix_window(
                digits, radix, multiplier, temporal_pairs
            )
    else:
        from number_compiler.arithmetic.carry.ordered_radix_response import (
            OrderedRadixResponse,
        )

        response = OrderedRadixResponse(radix, multiplier)
        checked = (
            response.open_window(digits)
            if temporal_pairs == 1
            else response.open_window_steps(
                digits,
                temporal_pairs,
                max_work=temporal_pairs * (width - temporal_pairs - 1),
            )
        )
        matches = output == bytes(checked)
    if not matches:
        raise ValueError("checked radix window action mismatch")
    return tuple(output)


def packed_window_work(width: int, temporal_pairs: int) -> int:
    """Conservatively reserve packed operand, row-bit and conversion work."""
    active = temporal_pairs * (width - temporal_pairs + 1)
    workspace = 20 * ((4 * width + 63) // 64) + 2 * width
    return 16 * width + 137 * (4 * active + 4 * temporal_pairs) + workspace


def _pack_decimal_nibbles(digits: bytes) -> int:
    """Pack checked decimal digits in source order, retaining leading zeros."""
    packed = bytearray((len(digits) + 1) // 2)
    offset = len(digits) % 2
    for position, digit in enumerate(digits):
        index = position + offset
        packed[index // 2] |= digit << (4 if index % 2 == 0 else 0)
    return int.from_bytes(packed, "big")


def try_open_h_pair(
    window: bytearray, radix: int, multiplier: int, *, action: OpenHAction | None = None
) -> bytearray | None:
    """Advance a supplied window's strict interior; absence declines cleanly.

    This binding does not authenticate an infinite source, infer a seam or
    power a temporal action. The caller retains source and work admission.
    """
    if action is None:
        action = resolve_open_h_pair()
    if action is None:
        return None
    result: object = None
    values: tuple[object, ...] = ()
    digits: object = None
    ports: object = None
    try:
        result = action(bytes(window), radix, multiplier, False)
        if type(result) is not tuple:
            raise ValueError("invalid open H native response")
        values = cast(tuple[object, ...], result)
        if len(values) != 2:
            raise ValueError("invalid open H native response")
        digits, ports = values
        if (
            type(digits) is not bytes
            or len(digits) != len(window) - 2
            or any(digit >= radix for digit in digits)
            or ports != b""
        ):
            raise ValueError("invalid open H native response")
        return bytearray(digits)
    finally:
        result = None
        values = ()
        digits = None
        ports = None

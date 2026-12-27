"""One-entry bounded rational query proposal with independent band checks."""

from __future__ import annotations

import os
from fractions import Fraction
from typing import cast

from number_compiler.arithmetic.fields.certified_floor_cache import PiFloorCheck
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    EOffset,
    certified_scaled_floor,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import (
    RootSeed,
    estimate_root_work,
    estimate_source_work,
)
from number_compiler.sequences.xor_rev8.fixed_marker_band import checked_high_zero_from
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    RootCanonicalityCheck,
    check_fixed_marker_witness,
)
from number_compiler.sequences.xor_rev8.fixed_marker_query import checked_integer_prefix
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    CheckedMarkerView,
    marker_whole_digits,
)


def _fields(value: object, size: int) -> tuple[object, ...]:
    if type(value) is tuple:
        fields = cast(tuple[object, ...], value)
        if len(fields) == size:
            return fields
    raise ValueError("invalid native XOR rational query packet")


def rational_query(
    source: object,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    """Attempt a conservative native proposal; all other domains decline."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY") != "1"
        or type(source) is not Fraction
        or not 0 < source.numerator <= 65535
        or not 1 < source.denominator <= 255
        or multiplier not in (2, 3)
        or (multiplier == 3 and source.denominator % 3 == 0)
        or not 1 <= high <= 20
        or not 1 <= fraction <= 24
        or bits < 128
        or work < 10_000
    ):
        return None
    from number_compiler.kernels import octal_word_module

    module = octal_word_module()
    kernel = getattr(module, "xor_rational_query_action", None)
    if not callable(kernel):
        return None
    packet = kernel(
        source.numerator, source.denominator, high, fraction, max_tail, multiplier
    )
    if packet is None:
        return None
    whole, _ = divmod(source.numerator, source.denominator)
    fields = _fields(packet, 6 if whole else 5)
    raw_bands, proposed_limit, source_digits, selected = fields[:4]
    proposed_integer = fields[4] if whole else None
    source_divmods = fields[-1]
    denominator = source.denominator
    if type(source_digits) is not int or type(source_divmods) is not int:
        raise ValueError("invalid native XOR source division accounting")
    expected_divmods = (
        min(source_digits, (denominator.bit_length() + 1) // 3)
        if denominator & (denominator - 1) == 0
        else source_digits
    )
    if source_divmods != expected_divmods:
        raise ValueError("invalid native XOR source division accounting")
    return _checked_query(
        source,
        multiplier,
        high,
        fraction,
        bits,
        work,
        max_tail,
        whole,
        raw_bands,
        proposed_limit,
        source_digits,
        selected,
        proposed_integer,
    )


def root_query(
    source: object,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    """Attempt an exact bounded square-root source with the shared issuer."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY") != "1"
        or type(source) is not RootSeed
        or source.degree != 2
        or type(source.radicand) is not Fraction
        or not 0 < source.radicand.numerator <= 255
        or not 1 <= source.radicand.denominator <= 255
        or multiplier not in (2, 3)
        or not 1 <= high <= 20
        or not 1 <= fraction <= 24
        or bits < 256
        or work < 30_000
    ):
        return None
    from math import isqrt as canonical_isqrt

    from number_compiler.kernels import octal_word_module
    from number_compiler.sequences.double_reverse import radix_window

    source_isqrt = getattr(radix_window, "isqrt", None)
    if source_isqrt is not canonical_isqrt:
        return None
    module = octal_word_module()
    kernel = getattr(module, "xor_root_query_action", None)
    if not callable(kernel):
        return None
    packet = kernel(
        source.radicand.numerator,
        source.radicand.denominator,
        high,
        fraction,
        max_tail,
        multiplier,
        source_isqrt,
    )
    if packet is None:
        return None
    (
        raw_bands,
        proposed_limit,
        source_digits,
        selected,
        proposed_integer,
        whole,
        root_calls,
        root_shifts,
        root_divisions,
        numerator_root,
        denominator_root,
        native_divisions,
        native_digits,
        native_trials,
        native_limb_ops,
        anchor_trials,
    ) = _fields(packet, 16)
    if (
        type(whole) is not int
        or not 0 <= whole <= 15
        or any(
            type(v) is not int
            for v in (
                root_calls,
                root_shifts,
                root_divisions,
                numerator_root,
                denominator_root,
                native_divisions,
                native_digits,
                native_trials,
                native_limb_ops,
                anchor_trials,
            )
        )
    ):
        raise ValueError("invalid native XOR root source anchor")
    p_root, q_root = cast(int, numerator_root), cast(int, denominator_root)
    p, q = source.radicand.numerator, source.radicand.denominator
    if not (0 <= p_root <= 15 and p_root * p_root <= p < (p_root + 1) ** 2):
        raise ValueError("native XOR numerator root anchor differs")
    if not (0 < q_root <= 15 and q_root * q_root <= q < (q_root + 1) ** 2):
        raise ValueError("native XOR denominator root anchor differs")
    if not whole * whole * q <= p < (whole + 1) ** 2 * q:
        raise ValueError("native XOR whole root anchor differs")
    if not (
        0 <= cast(int, root_calls) <= 6
        and 0 <= cast(int, root_shifts) <= 3
        and 0 <= cast(int, root_divisions) <= 3
    ):
        raise ValueError("native XOR root acquisition count differs")
    expected_anchor_trials = 4 * (2 + int(q_root * q_root != q))
    if root_calls != 0 or anchor_trials != expected_anchor_trials:
        raise ValueError("native XOR root acquisition count differs")
    if native_divisions != 1:
        raise ValueError("native XOR root division count differs")
    if not (
        type(source_digits) is int
        and type(native_digits) is int
        and type(native_trials) is int
        and type(native_limb_ops) is int
        and native_digits == source_digits
        and 1 <= native_digits <= 32
        and native_digits <= native_trials <= 8 * native_digits
        and native_limb_ops == 8 * native_digits + 6 * native_trials
        and root_shifts == 0
        and root_divisions == 0
    ):
        raise ValueError("native XOR root limb work differs")
    return _checked_query(
        source,
        multiplier,
        high,
        fraction,
        bits,
        work,
        max_tail,
        whole,
        raw_bands,
        proposed_limit,
        source_digits,
        selected,
        proposed_integer,
    )


def pi_query(
    source: object,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    """Propose a bounded Machin source; every band remains independently checked."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY") != "1"
        or type(source) is not PiOffset
        or source.offset > 4095
        or multiplier not in (2, 3)
        or not 1 <= high <= 20
        or not 1 <= fraction <= 24
        or bits < 256
        or work < 100_000
        or not 8 <= max_tail <= 512
    ):
        return None
    from number_compiler.kernels import octal_word_module

    kernel = getattr(octal_word_module(), "xor_pi_query_action", None)
    if not callable(kernel):
        return None
    packet = kernel(source.offset, high, fraction, max_tail, multiplier)
    if packet is None:
        return None
    (
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
        whole,
        refinements,
        divisions,
        division_chunks,
    ) = _fields(packet, 9)
    if (
        type(whole) is not int
        or whole != source.offset + 3
        or type(refinements) is not int
        or not 2 <= refinements <= 4
        or type(divisions) is not int
        or not 1 <= divisions <= 10_000
        or type(division_chunks) is not int
        or division_chunks != 6 * divisions
    ):
        raise ValueError("invalid native XOR pi source accounting")
    return _checked_query(
        source,
        multiplier,
        high,
        fraction,
        bits,
        work,
        max_tail,
        whole,
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
    )


def affine_query(
    source: object,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    """Propose a bounded (a + sqrt(c))/d source; the witness remains independent."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY") != "1"
        or type(source) is not AffineRoot
        or source.b != 1
        or source.a > 15
        or source.c > 255
        or source.d > 15
        or multiplier not in (2, 3)
        or not 1 <= high <= 20
        or not 1 <= fraction <= 24
        or bits < 256
        or work < 100_000
        or not 8 <= max_tail <= 512
    ):
        return None
    from number_compiler.kernels import octal_word_module

    kernel = getattr(octal_word_module(), "xor_affine_query_action", None)
    if not callable(kernel):
        return None
    packet = kernel(source.a, source.c, source.d, high, fraction, max_tail, multiplier)
    if packet is None:
        return None
    (
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
        whole,
        refinements,
        divisions,
        chunks,
        root_digits,
        trials,
        limb_ops,
        anchor_trials,
    ) = _fields(packet, 13)
    if (
        type(whole) is not int
        or not 0 <= whole <= 30
        or type(refinements) is not int
        or not 2 <= refinements <= 4
        or type(divisions) is not int
        or not 1 <= divisions <= 100
        or type(chunks) is not int
        or chunks != 6 * divisions
        or type(root_digits) is not int
        or root_digits != source_digits
        or type(trials) is not int
        or not root_digits <= trials <= 8 * root_digits
        or type(limb_ops) is not int
        or limb_ops != 8 * root_digits + 6 * trials
        or type(anchor_trials) is not int
        or anchor_trials != 4
    ):
        raise ValueError("invalid native XOR affine source accounting")
    return _checked_query(
        source,
        multiplier,
        high,
        fraction,
        bits,
        work,
        max_tail,
        whole,
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
    )


def e_query(
    source: object,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    """Propose a bounded e source; the certified witness remains independent."""
    if (
        os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY") != "1"
        or type(source) is not EOffset
        or source.offset > 4095
        or multiplier not in (2, 3)
        or not 1 <= high <= 20
        or not 1 <= fraction <= 24
        or bits < 256
        or work < 100_000
        or not 8 <= max_tail <= 512
    ):
        return None
    from number_compiler.kernels import octal_word_module

    kernel = getattr(octal_word_module(), "xor_e_query_action", None)
    if not callable(kernel):
        return None
    packet = kernel(source.offset, high, fraction, max_tail, multiplier)
    if packet is None:
        return None
    (
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
        whole,
        refinements,
        divisions,
        chunks,
        factorial_steps,
        operations,
    ) = _fields(packet, 11)
    if (
        type(whole) is not int
        or whole != source.offset + 2
        or type(refinements) is not int
        or not 2 <= refinements <= 4
        or type(divisions) is not int
        or not 1 <= divisions <= 10_000
        or type(chunks) is not int
        or chunks != 6 * divisions
        or type(factorial_steps) is not int
        or not refinements <= factorial_steps <= 256
        or type(operations) is not int
        or not 1 <= operations <= 100_000
    ):
        raise ValueError("invalid native XOR e source accounting")
    return _checked_query(
        source,
        multiplier,
        high,
        fraction,
        bits,
        work,
        max_tail,
        whole,
        raw_bands,
        limit,
        source_digits,
        selected,
        integer,
    )


def _checked_query(
    source: Fraction | RootSeed | PiOffset | AffineRoot | EOffset,
    multiplier: int,
    high: int,
    fraction: int,
    bits: int,
    work: int,
    max_tail: int,
    whole: int,
    raw_bands: object,
    proposed_limit: object,
    source_digits: object,
    selected: object,
    proposed_integer: object,
) -> tuple[int, int, tuple[int, ...], int | None] | None:
    whole_digits = marker_whole_digits(whole)
    width = len(whole_digits)
    bands = _fields(raw_bands, 3)
    if (
        type(proposed_limit) is not int
        or not width <= proposed_limit <= (min(10, width + high) if width else 1)
        or (width > 0 and type(proposed_integer) is not int)
        or type(source_digits) is not int
        or not 1 <= source_digits <= 32
        or type(selected) is not int
        or selected != 2 + (fraction + 19) // 20 + int(width > 0)
    ):
        raise ValueError("invalid native XOR query geometry")

    real_costs: dict[int, int] = {}
    pi_floor = PiFloorCheck(source, bits) if type(source) is PiOffset else None

    def real_cost(precision: int) -> int:
        if precision not in real_costs:
            total = 0

            def charge_pi(units: int) -> None:
                nonlocal total
                total += units

            if type(source) is PiOffset and pi_floor is not None:
                pi_floor.read(source, precision, bits, charge_pi, radix=8)
            elif isinstance(source, (AffineRoot, EOffset)):
                certified_scaled_floor(source, precision, bits, charge_pi, radix=8)
            else:
                raise TypeError("real cost requires a supported source")
            real_costs[precision] = total
        return real_costs[precision]

    root_canonicality = (
        RootCanonicalityCheck(source, bits) if type(source) is RootSeed else None
    )
    checked: list[FixedMarkerWitness] = []
    observed_lengths: list[int] = []
    views: list[CheckedMarkerView] = []
    integer_digits: tuple[int, ...] | None = None
    for index, (raw, start, count) in enumerate(
        zip(bands, (0, width, -fraction), (1, high, fraction), strict=True)
    ):
        raw_fraction, product, lower, left, right, output, incoming, issuer_work = (
            _fields(raw, 8)
        )
        if (
            any(
                type(item) is not bytes
                for item in (raw_fraction, product, lower, left, right, output)
            )
            or type(incoming) is not int
            or type(issuer_work) is not int
        ):
            raise ValueError("invalid native XOR rational band fields")
        raw_fraction = cast(bytes, raw_fraction)
        product = cast(bytes, product)
        lower = cast(bytes, lower)
        left = cast(bytes, left)
        right = cast(bytes, right)
        output = cast(bytes, output)
        if (
            not 1 <= len(lower) <= min(max_tail, 8)
            or len(raw_fraction) > 32
            or len(product) > 32 + width
            or len(left) != count
            or len(right) != count
            or len(output) != count
        ):
            raise ValueError("invalid native XOR rational band extent")
        length = len(lower)
        common_work = (
            width * (whole.bit_length() + 2)
            + 2 * len(product)
            + length
            + 3 * count
            + 3 * length * (length - 1) // 2
            + 2 * length
        )
        if isinstance(source, Fraction):
            expected_work = (
                common_work
                + len(raw_fraction) * (source.denominator.bit_length() + 9)
                + (source.denominator.bit_length() ** 2 if multiplier == 3 else 0)
            )
        elif isinstance(source, (PiOffset, AffineRoot, EOffset)):
            if len(raw_fraction) not in (8, 16, 32):
                raise ValueError("native XOR real precision differs")
            # The independent witness below measures the actual source cost.
            expected_work = None
        else:
            if len(raw_fraction) not in (8, 16, 32):
                raise ValueError("native XOR root precision differs")
            expected_work = (
                common_work
                + len(raw_fraction)
                + 2 * estimate_root_work(source.radicand.numerator.bit_length(), 2)
                + estimate_root_work(source.radicand.denominator.bit_length(), 2)
                + sum(
                    3 * estimate_source_work(source.radicand, 2, precision, 8)
                    + 8 * precision
                    for precision in (8, 16, 32)
                    if precision <= len(raw_fraction)
                )
            )
        if (
            expected_work is not None and issuer_work != expected_work
        ) or issuer_work > work:
            raise ValueError("native XOR rational issuer charge differs")
        witness = FixedMarkerWitness(
            tuple(whole_digits),
            tuple(raw_fraction),
            tuple(product),
            tuple(lower),
            tuple(zip(left, right, strict=True)),
            tuple(output),
            incoming,
        )
        spent = issuer_work

        def charge(units: int) -> None:
            nonlocal spent
            if units > work - spent:
                raise BudgetExhausted("fixed-marker source exceeds work budget")
            spent += units

        checked_start = check_fixed_marker_witness(
            source,
            multiplier,
            start,
            count,
            witness,
            max_state_bits=bits,
            max_tail_digits=max_tail,
            charge=charge,
            _root_canonicality=root_canonicality,
            _pi_floor=pi_floor,
            _pi_cost_observer=real_costs.__setitem__
            if isinstance(source, (PiOffset, AffineRoot, EOffset))
            else None,
        )
        if isinstance(source, (PiOffset, AffineRoot, EOffset)):
            expected_work = (
                common_work
                + len(raw_fraction)
                + real_cost(0)
                + sum(
                    real_cost(precision)
                    for precision in (8, 16, 32)
                    if precision <= len(raw_fraction)
                )
            )
            if issuer_work != expected_work:
                raise ValueError("native XOR real issuer charge differs")
        if index == 1:
            charge(width + high + 1)
            if type(checked_start) is not int or not 0 <= checked_start < multiplier:
                raise ValueError("high-support prefix carry was not checked")
            limit = checked_high_zero_from(
                width, multiplier, witness.band_pairs, witness.output
            )
            if limit != proposed_limit:
                raise ValueError("native XOR high synchronization differs")
            high_view = CheckedMarkerView(
                source, bits, multiplier, width, high, spent, witness
            )
            integer_digits = (
                checked_integer_prefix(
                    views[0],
                    high_view,
                    source=source,
                    max_state_bits=bits,
                    width=width,
                    limit=limit,
                    multiplier=multiplier,
                    work=work,
                    first_digits=checked[0].output,
                    high_digits=witness.output,
                )
                if limit
                else ()
            )
            if integer_digits is None:
                return None
            if width:
                encoded = sum(
                    digit << (3 * i) for i, digit in enumerate(integer_digits)
                )
                if encoded != proposed_integer:
                    raise ValueError("native XOR integer projection differs")
        checked.append(witness)
        views.append(
            CheckedMarkerView(source, bits, multiplier, start, count, spent, witness)
        )
        observed_lengths.append(len(raw_fraction))
    if max(observed_lengths) != source_digits:
        raise ValueError("native XOR source acquisition count differs")
    if integer_digits is None:
        raise ValueError("native XOR integer projection is missing")
    integer = sum(digit << (3 * i) for i, digit in enumerate(integer_digits))
    fractional = tuple(reversed(checked[2].output))
    floor_value = integer if any(digit < 7 for digit in fractional) else None
    return integer, proposed_limit, fractional, floor_value

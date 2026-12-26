"""One-entry bounded rational query proposal with independent band checks."""

from __future__ import annotations

import os
from fractions import Fraction
from typing import cast

from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.xor_rev8.fixed_marker_band import checked_high_zero_from
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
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
        or not 0 < source.numerator < source.denominator <= 255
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
    raw_bands, proposed_limit, source_digits, selected = _fields(packet, 4)
    bands = _fields(raw_bands, 3)
    if (
        type(proposed_limit) is not int
        or proposed_limit not in (0, 1)
        or type(source_digits) is not int
        or not 1 <= source_digits <= 32
        or type(selected) is not int
        or selected != 2 + (fraction + 19) // 20
    ):
        raise ValueError("invalid native XOR rational query geometry")

    checked: list[FixedMarkerWitness] = []
    observed_lengths: list[int] = []
    for index, (raw, start, count) in enumerate(
        zip(bands, (0, 0, -fraction), (1, high, fraction), strict=True)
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
            or len(product) > 32
            or len(left) != count
            or len(right) != count
            or len(output) != count
        ):
            raise ValueError("invalid native XOR rational band extent")
        length = len(lower)
        expected_work = (
            (source.denominator.bit_length() ** 2 if multiplier == 3 else 0)
            + len(raw_fraction) * (source.denominator.bit_length() + 9)
            + 2 * len(product)
            + length
            + 3 * count
            + 3 * length * (length - 1) // 2
            + 2 * length
        )
        if issuer_work != expected_work or issuer_work > work:
            raise ValueError("native XOR rational issuer charge differs")
        witness = FixedMarkerWitness(
            (),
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
        )
        if index == 1:
            charge(high + 1)
            if checked_start != 0:
                raise ValueError("high-support prefix carry was not checked")
            limit = checked_high_zero_from(
                0, multiplier, witness.band_pairs, witness.output
            )
            if limit != proposed_limit:
                raise ValueError("native XOR high synchronization differs")
            if (
                witness.incoming != checked[0].incoming
                or witness.output[0] != checked[0].output[0]
            ):
                raise ValueError("native XOR checked band seam differs")
        checked.append(witness)
        observed_lengths.append(len(raw_fraction))
    if max(observed_lengths) != source_digits:
        raise ValueError("native XOR source acquisition count differs")
    integer = checked[0].output[0] if proposed_limit else 0
    fractional = tuple(reversed(checked[2].output))
    floor_value = integer if any(digit < 7 for digit in fractional) else None
    return integer, proposed_limit, fractional, floor_value

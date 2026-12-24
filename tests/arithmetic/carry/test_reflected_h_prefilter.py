"""Necessary suffix condition for automatic periodic admission."""

from __future__ import annotations

import random
from collections.abc import Callable
from typing import cast

from number_compiler.arithmetic.carry import reflected_h_power
from number_compiler.arithmetic.carry.reflected_h_periodic import periodic_cell_parts
from number_compiler.arithmetic.carry.reflected_h_prefilter import may_have_small_period
from tests.support.private_attributes import private_test_attribute


def test_suffix_filter_keeps_full_classifier_matches() -> None:
    inlet = cast(
        Callable[[tuple[int, ...], int, int], tuple[tuple[int, ...], int]],
        private_test_attribute(reflected_h_power, "_padded_h_inlet"),
    )
    rng = random.Random(120396)
    matches = {1792: 0, 1793: 0}
    for case in range(128):
        motif = [rng.randrange(10) for _ in range(rng.randint(1, 16))]
        digits = [rng.randrange(10) for _ in range(rng.randrange(5))]
        digits += (motif * 450)[: rng.randrange(300, 450)]
        digits += [rng.randrange(10) for _ in range(rng.randrange(5))]
        digits[-1] = rng.randrange(1, 10)
        seed = sum(digit * 10**i for i, digit in enumerate(digits))
        for generation in matches:
            cells, _ = inlet(tuple(digits), generation, 5)
            if periodic_cell_parts(cells) is not None:
                matches[generation] += 1
                assert may_have_small_period(seed, generation), case
    assert all(matches.values())


def test_short_inputs_are_not_rejected() -> None:
    assert may_have_small_period(123, 1793)

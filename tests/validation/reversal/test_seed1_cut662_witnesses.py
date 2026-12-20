"""Finite anchor witnesses for the conditional 10^-662 tenths transfer.

Migrated from the retired ``finite_radix_bridge.c`` check. Under the
fixed-scale contract, ``10^-662`` at even tick ``2k`` has tenths digit equal to
one-based LSD depth 662 (zero-based index 661) of the integer seed-1 orbit.
These seven finite ticks record the sharp entry mismatch (16444 vs 18172),
the first matching return (16446 vs 18174), and the maximal-divisor splits
(16448 vs 17024 and 17312). They do not discharge the all-future cut-662 guard
assumed by ``Double_Reverse_Exact_Seeds.even_cut_662``.
"""

from __future__ import annotations

import pytest

from number_compiler import DoubleReverseTermQuery, NumberCompiler

pytestmark = pytest.mark.validation

_CUT662_WITNESSES: tuple[tuple[int, int], ...] = (
    (16444, 9),
    (16446, 4),
    (16448, 8),
    (17024, 4),
    (17312, 2),
    (18172, 7),
    (18174, 4),
)


def test_seed1_cut662_finite_anchor_witnesses() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for tick, expected in _CUT662_WITNESSES:
        term = compiler.project(
            DoubleReverseTermQuery(
                tick, seed=1, max_steps=20_000, max_state_bits=100_000
            )
        )
        assert term.digit(661) == expected

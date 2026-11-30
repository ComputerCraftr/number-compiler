"""Bind the developer closure to one exact row from an installed native build."""

from __future__ import annotations

import os
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from unittest.mock import patch

from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse import temporal_carry_spacetime as native
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)


def test_source() -> None:
    # Load only the developer verifier by path. Number Compiler itself must come
    # from the wheel, and the verifier is unavailable to the installed runtime.
    proof = run_path(
        str(
            Path(__file__).resolve().parents[3]
            / "devtools/experiments/double_reverse/reflected_boundary_closure.py"
        )
    )
    os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "1"
    os.environ["NUMBER_COMPILER_ENABLE_REV10_DENSE"] = "1"
    with DoubleReverseTerm(1, 9956, max_steps=12000, max_state_bits=24000) as term:
        term.prepare_endpoint()
        counters = term.resource_ledger.counters
        counted = (
            keys.DOUBLE_REVERSE_HASHLIFE_CONES,
            keys.DOUBLE_REVERSE_HASHLIFE_TILE_SELECTIONS,
            keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS,
        )
        before = tuple(counters.get(key, 0) for key in counted)
        assert before[-1] > 0, "source control requires the native wheel"
        with (
            patch.object(
                DoubleReverseTerm, "prepare_endpoint", side_effect=AssertionError
            ),
            patch.object(
                DoubleReverseTemporalHashlife, "_cone_step", side_effect=AssertionError
            ),
            patch.object(native, "_reflected_kernel", side_effect=AssertionError),
        ):
            roots = proof["issued_boundary_roots"](term, 434)
            assert (roots.width, roots.phase) == (4978, 0)
            # Independent literal snapshots at 9956 and 9957.
            assert sha256(roots.current_low).hexdigest() == (
                "fd24ed760892dfc0af70a8f533acfd586ef6bb1cad79e6a81b0659697c51ffa5"
            )
            assert sha256(roots.following_low).hexdigest() == (
                "bc62bde10e16a3f57c7dc7c7f1b999921da102f8889f8e1fb42ddcbf44dc049b"
            )
            candidate = proof["candidate_reflected_period"](
                roots.current_low,
                roots.following_low,
                max_states=10000,
                max_period=2048,
            )
            assert candidate == 1728
            checked = proof["close_reflected_boundary"](
                roots.current_low,
                roots.following_low,
                width=415,
                period=candidate,
                max_states=20000,
                max_edges=200000,
            )
            assert checked.ends(9967 - 9956) == checked.ends(11695 - 9956)
            assert sum(checked.physical_growth) == 864
        assert tuple(counters.get(key, 0) for key in counted) == before


if __name__ == "__main__":
    test_source()

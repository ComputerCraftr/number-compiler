"""Exercise a source-issued action in each installed wheel."""

import json
import sys
from pathlib import Path
from typing import Never
from unittest.mock import patch

import number_compiler
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.sequences.double_reverse import temporal_carry_spacetime as carry
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm

assert number_compiler.__file__ is not None
assert (
    Path(number_compiler.__file__).resolve().is_relative_to(Path(sys.prefix).resolve())
)

mode = sys.argv[1]
assert mode in ("native", "pure")
assert (reflected_multiply_module() is not None) == (mode == "native")

ticks = 512
with DoubleReverseTerm(
    73,
    ticks,
    max_steps=ticks,
    max_state_bits=8192,
    max_context_nodes=1_000_000,
    max_cache_entries=100_000,
) as term:
    adapter = term.source_adapter
    engine = adapter.temporal_hashlife
    entry = adapter.certified_prefix_entry(
        ticks, max_prefix=16, require_even_remainder=True
    )
    assert entry.certified_phase is not None
    root = engine.root_of(entry.target)
    action = engine.advance_action(
        root, (ticks - entry.physical_steps) // 2, entry.certified_phase
    )
    target = engine.root_of(action.target)
    expected = 73
    for _ in range(ticks):
        expected = 2 * int(str(expected)[::-1])
    assert int("".join(map(str, adapter.arena.materialize(target)))) == expected

    def forbidden() -> Never:
        raise AssertionError("issued action reopened native acquisition")

    ledger = adapter.ledger
    ledger.max_nodes = ledger.nodes
    ledger.max_cache_entries = ledger.entries
    before = (ledger.nodes, ledger.entries, ledger.peak_nodes, ledger.peak_entries)
    with patch.object(carry, "_reflected_kernel", forbidden):
        assert carry.try_native_source_suffix(adapter, ticks) == target
        assert (
            ledger.nodes,
            ledger.entries,
            ledger.peak_nodes,
            ledger.peak_entries,
        ) == before
        ledger.max_cache_entries -= 1
        try:
            carry.try_native_source_suffix(adapter, ticks)
        except BlockContextBudgetExceeded:
            pass
        else:
            raise AssertionError("issued action ignored the current cache cap")
        ledger.max_cache_entries += 1
    print(json.dumps({"value": str(expected), "retained": before[:2]}))

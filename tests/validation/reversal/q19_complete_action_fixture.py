"""Check complete Q19 source-action reuse inside an installed wheel."""

import os
import sys
from pathlib import Path
from typing import Never
from unittest.mock import patch

import number_compiler
from number_compiler.arithmetic.carry import native_reverse_actions
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.reverse_add import (
    REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS,
)
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)

assert number_compiler.__file__ is not None
assert (
    Path(number_compiler.__file__).resolve().is_relative_to(Path(sys.prefix).resolve())
)
os.environ["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "1"
seed = int("1" * 500 + "8" * 500)
for _ in range(202):
    seed += int(str(seed)[::-1])
expected = seed
ticks = 1024
for _ in range(ticks):
    expected += int(str(expected)[::-1])

ledger = ResourceLedger()
owner = ReversePairQ19OutputOwner(ledger, tuple(map(int, reversed(str(seed)))), base=10)
try:
    first = owner.publish_broadword_source(ticks)
    assert tuple(owner.iter_digits(first)) == tuple(map(int, reversed(str(expected))))
    native_bands = ledger.counters.get("native_pair_bands", 0)
    if sys.argv[1] == "native":
        assert native_bands > 0
    else:
        assert native_bands == 0
    before = (ledger.nodes, ledger.entries, ledger.peak_nodes, ledger.peak_entries)
    ledger.max_nodes, ledger.max_cache_entries = before[:2]

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("complete action reopened its source or native tiles")

    with (
        patch.object(PackedQ19, "from_digits", forbidden),
        patch.object(owner, "_resume_owned_broadword_frame", forbidden),
        patch.object(owner, "_full_summary", forbidden),
        patch.object(native_reverse_actions, "native_folded_pair_action", forbidden),
    ):
        assert owner.publish_broadword_source(ticks) is first
    assert ledger.counters["reverse_q19_complete_action_hits"] == 1
    assert ledger.counters.get("native_pair_bands", 0) == native_bands
    assert (
        ledger.nodes,
        ledger.entries,
        ledger.peak_nodes,
        ledger.peak_entries,
    ) == before
finally:
    owner.dispose()
assert ledger.nodes == ledger.entries == 0

# Pointed digits use an independently guarded interior return.  The complete
# action above remains a separate demand with its own source authority.
for digit in (1, 5):
    start = int(str(digit) * 200)
    literal = start
    for _ in range(12):
        literal += int(str(literal)[::-1])
    term = ReverseAddPoweredTerm(start, 12)
    assert term.digit(80) == int(str(literal)[-81])
    counts = term.resource_ledger.counters
    assert counts[REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS] == 1
    assert counts.get("reverse_q19_primitive_pair_applications", 0) == 0
    assert counts.get("reverse_q19_punctured_t4_applications", 0) == 0
    term.source_workspace().dispose()
    assert term.resource_ledger.nodes == term.resource_ledger.entries == 0

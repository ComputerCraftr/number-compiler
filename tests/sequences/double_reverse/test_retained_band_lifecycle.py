"""The compiler retention bound must not invalidate an issued SLP cursor."""

from __future__ import annotations

from unittest.mock import patch

import pytest

from number_compiler import DoubleReverseTermQuery, NumberCompiler
from number_compiler.api import number_api
from number_compiler.api.reverse_payloads import DoubleReverseTermPayload
from number_compiler.arithmetic.automata.slp_walks import iter_symbols
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.double_reverse import translated_source

_SEED_TEXT = "1734881234567890" * 16
_QUERY = DoubleReverseTermQuery(1, seed=int(_SEED_TEXT))
_LITERAL = tuple(map(int, reversed(str(2 * int(_SEED_TEXT[::-1])))))


def test_evicted_compiler_owner_keeps_live_cursor_and_reacquires_exactly(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Force owner retirement with a small deterministic endpoint. This is a
    # soft sharing cutoff, not a ceiling on either caller's live request.
    monkeypatch.setattr(number_api, "_DOUBLE_REVERSE_RETENTION", (360, 100))
    compiler = NumberCompiler()
    first = compiler.project(_QUERY)
    first_ledger = first.resource_ledger()
    assert first_ledger is not None
    assert compiler.project(_QUERY).resource_ledger() is first_ledger
    assert isinstance(first.payload, DoubleReverseTermPayload)
    cursor = first.payload.term.iter_digits()
    try:
        assert next(cursor) == _LITERAL[0]
        assert compiler.powered_cache_info()["retained_terms"] == 0
        reacquired = compiler.project(_QUERY)
        assert reacquired.resource_ledger() is not first_ledger

        # Read via a cold owner, then verify the complete old and new owners
        # both answer a warm subinterval using one clipped walk each.
        with patch.object(
            translated_source, "iter_symbols", wraps=iter_symbols
        ) as walk:
            assert reacquired.read_digit_band(0, 200) == _LITERAL[:200]
            assert walk.call_count == 1
            assert first.read_digit_band(19, 132) == _LITERAL[19:151]
            assert reacquired.read_digit_band(19, 132) == _LITERAL[19:151]
            assert walk.call_count == 3
            assert all(call.kwargs["reverse"] for call in walk.call_args_list)
        assert tuple(cursor) == _LITERAL[1:]
        assert compiler.powered_cache_info()["retained_terms"] == 0
    finally:
        cursor.close()


@pytest.mark.parametrize(
    ("nodes", "entries", "message"),
    ((100, None, "node budget"), (None, 100, "cache budget")),
)
def test_soft_retention_does_not_relax_explicit_band_limits(
    monkeypatch: pytest.MonkeyPatch,
    nodes: int | None,
    entries: int | None,
    message: str,
) -> None:
    monkeypatch.setattr(number_api, "_DOUBLE_REVERSE_RETENTION", (360, 100))
    compiler = NumberCompiler(max_context_nodes=nodes, max_cache_entries=entries)
    with pytest.raises(BlockContextBudgetExceeded, match=message):
        compiler.project(_QUERY).read_digit_band(0, 10)

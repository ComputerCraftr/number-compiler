"""Source-bound Q19 first-hit admission and exact fallback controls."""

import pytest

from number_compiler.api import (
    FirstPalindromeQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.sequences.reverse_add.carry_boundary.temporal_port_quotient import (
    decimal_width_upper_bound,
    q19_transition_scratch_nodes,
)
from number_compiler.sequences.reverse_add.execution import q19_event_spans
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
)

_RUN = 40
_HORIZON = _RUN // 2
_SOURCE = int("9" * _RUN + "1" * (2 * _RUN) + "7" * _RUN)


def _query(seed: int, horizon: int) -> FirstPalindromeQuery:
    return FirstPalindromeQuery(ReverseAddTermQuery(0, seed=seed), horizon)


def _literal_first(seed: int, horizon: int) -> int | None:
    for tick in range(1, horizon + 1):
        seed += int(str(seed)[::-1])
        if str(seed) == str(seed)[::-1]:
            return tick
    return None


def test_source_guard_skips_decode_and_rejects_mutations(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    decodes: list[int] = []
    leaves: list[int] = []
    original_leaf = q19_event_spans.scan_palindrome_span

    def counted_digits(seed: int, base: int) -> tuple[int, ...]:
        decodes.append(seed)
        return digits_lsd(seed, base)

    def counted_leaf(source: PackedQ19, span: int) -> int | PackedQ19:
        leaves.append(span)
        return original_leaf(source, span)

    monkeypatch.setattr(q19_event_spans, "digits_lsd", counted_digits)
    monkeypatch.setattr(q19_event_spans, "scan_palindrome_span", counted_leaf)
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.first_palindrome(_query(_SOURCE, _HORIZON)) == _literal_first(
        _SOURCE, _HORIZON
    )
    assert decodes == [] and leaves == []
    for altered in (_SOURCE - 1, _SOURCE + 1, _SOURCE + 10**_RUN):
        assert compiler.first_palindrome(_query(altered, _HORIZON)) == _literal_first(
            altered, _HORIZON
        )
        assert decodes[-1] == altered
    assert _SOURCE % 1000 == (_SOURCE + 10**_RUN) % 1000 == 777
    assert compiler.first_palindrome(_query(_SOURCE, _HORIZON + 1)) == _literal_first(
        _SOURCE, _HORIZON + 1
    )
    assert decodes[-1] == _SOURCE


def test_source_guard_preserves_event_and_workspace_limits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with pytest.raises(BlockContextBudgetExceeded):
        NumberCompiler(shared_cache=False, max_context_nodes=0).first_palindrome(
            _query(_SOURCE, _HORIZON)
        )
    baseline_nodes = q19_transition_scratch_nodes(
        decimal_width_upper_bound(_SOURCE) + _HORIZON + 1
    )
    decodes: list[int] = []

    def counted_digits(seed: int, base: int) -> tuple[int, ...]:
        decodes.append(seed)
        return digits_lsd(seed, base)

    monkeypatch.setattr(q19_event_spans, "digits_lsd", counted_digits)
    assert (
        NumberCompiler(
            shared_cache=False, max_context_nodes=baseline_nodes
        ).first_palindrome(_query(_SOURCE, _HORIZON))
        is None
    )
    assert decodes == [_SOURCE]
    monkeypatch.setattr(q19_event_spans, "DEFAULT_EVENT_STEP_BUDGET", _HORIZON - 1)
    with pytest.raises(UnresolvedSequenceTerm):
        NumberCompiler(shared_cache=False).first_palindrome(_query(_SOURCE, _HORIZON))

"""First-round source issuance preserves physical cuts and budgets."""

from unittest.mock import patch

import pytest

from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_initial_action import _INITIAL_SAFE_OFFSET
from number_compiler.sequences.comma.weighted_index_locator import ORIGIN_INDEX

_FLAG = "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"


def _value(index: int, *, max_work: int = 1_000_000) -> int:
    owner = RankFreeCommaTerm(index, max_work=max_work, shared_cache=False)
    try:
        return owner.materialize()
    finally:
        owner.close()


def test_initial_cut_has_exact_one_based_origin_and_no_prefix_group(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(_FLAG, raising=False)
    with patch(
        "number_compiler.sequences.comma.crt_origin_group.origin_group",
        side_effect=AssertionError("value acquired clock prefix"),
    ):
        assert _value(ORIGIN_INDEX, max_work=500) == 19_999_999_999
        assert _value(ORIGIN_INDEX + 1, max_work=500) == 20_000_000_091


def test_initial_cut_boundary_and_resource_comparability(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    indices = (
        ORIGIN_INDEX - 1,
        ORIGIN_INDEX,
        ORIGIN_INDEX + _INITIAL_SAFE_OFFSET,
        ORIGIN_INDEX + _INITIAL_SAFE_OFFSET + 1,
    )
    monkeypatch.setenv(_FLAG, "0")
    expected = [_value(index) for index in indices]
    with pytest.raises(ValueError, match="max-comma-work"):
        _value(ORIGIN_INDEX, max_work=500)
    assert _value(ORIGIN_INDEX, max_work=1250) == expected[1]
    monkeypatch.delenv(_FLAG)
    assert [_value(index) for index in indices] == expected
    assert _value(ORIGIN_INDEX, max_work=1250) == expected[1]
    with pytest.raises(ValueError, match="max-comma-work"):
        _value(ORIGIN_INDEX, max_work=1)


def test_initial_cut_refuses_unstable_source_revision(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(_FLAG, raising=False)
    with patch(
        "number_compiler.sequences.comma.indexed_source_cycle.IndexedSourceCycle.export_revision",
        return_value=None,
    ):
        with pytest.raises(PermissionError, match="stable source revision"):
            _value(ORIGIN_INDEX)

"""First-round source issuance preserves physical cuts and budgets."""

from unittest.mock import patch

import pytest

from number_compiler.sequences.comma.indexed_source_cycle import IndexedSourceCycle
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_initial_action import (
    INITIAL_SAFE_OFFSET,
    INITIAL_STOP_OFFSET,
)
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
        ORIGIN_INDEX + INITIAL_SAFE_OFFSET,
        ORIGIN_INDEX + INITIAL_SAFE_OFFSET + 1,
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


def _clock(index: int, *, max_work: int = 1_000_000) -> dict[str, int]:
    owner = RankFreeCommaTerm(index, max_work=max_work, shared_cache=False)
    try:
        return owner.clock()
    finally:
        owner.close()


def test_initial_clock_keeps_grouping_and_first_fork(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    indices = (ORIGIN_INDEX, ORIGIN_INDEX + 1, ORIGIN_INDEX + INITIAL_SAFE_OFFSET)
    monkeypatch.setenv(_FLAG, "0")
    expected = [_clock(index) for index in indices]
    monkeypatch.delenv(_FLAG)
    with (
        patch.object(IndexedSourceCycle, "clock_rounds", side_effect=AssertionError),
        patch(
            "number_compiler.sequences.comma.source_clock_observation.read_legacy_clock",
            side_effect=AssertionError,
        ),
    ):
        actual = [_clock(index) for index in indices]
    assert actual == expected
    # Comma_Symbolic_N2_Three_Decades.comma_symbolic_n2_to_first_fork.
    first = actual[0]
    assert (first["writer_source"], first["writer_first_stop"]) == (
        19_999_999_999,
        6_999_999_999_963,
    )
    assert first["writer_stop_steps"] == 143_298_005_692
    assert first["writer_elapsed_decades"] == 2
    assert actual[1]["seam_steps"] == first["seam_steps"] + 1

    with pytest.raises(ValueError, match="max-comma-work"):
        _clock(ORIGIN_INDEX, max_work=50)


def test_initial_clock_refuses_unstable_source_revision(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv(_FLAG, raising=False)
    with (
        patch.object(IndexedSourceCycle, "export_revision", return_value=None),
        pytest.raises(PermissionError, match="stable source revision"),
    ):
        _clock(ORIGIN_INDEX)


def test_initial_value_issues_exact_stop_without_visitor(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    stop = ORIGIN_INDEX + INITIAL_STOP_OFFSET
    indices = (ORIGIN_INDEX + INITIAL_SAFE_OFFSET + 1, stop - 1, stop)
    monkeypatch.setenv(_FLAG, "0")
    expected = [_value(index) for index in indices]
    assert expected[-1] == 6_999_999_999_963
    expected_next = _value(stop + 1)
    monkeypatch.delenv(_FLAG)
    with (
        patch(
            "number_compiler.sequences.comma.indexed_source_cycle."
            "source20_cycle_cut_from_blocks",
            side_effect=AssertionError("initial value entered legacy visitor"),
        ),
        patch.object(
            IndexedSourceCycle,
            "clock_cycle",
            side_effect=AssertionError("initial value decoded the complete cycle"),
        ),
        patch(
            "number_compiler.sequences.comma.source_initial_clock.origin_group",
            side_effect=AssertionError("initial value collected clock prefix"),
        ),
    ):
        assert [_value(index) for index in indices] == expected
        assert _value(stop + 1) == expected_next
    assert _value(stop + 1) == expected_next


def test_first_post_fork_clock_uses_two_source_rows_without_crt_or_visitor(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    index = ORIGIN_INDEX + INITIAL_STOP_OFFSET + 1
    monkeypatch.setenv(_FLAG, "0")
    expected = _clock(index)
    monkeypatch.delenv(_FLAG)
    with (
        patch.object(
            IndexedSourceCycle,
            "clock_cycle",
            side_effect=AssertionError("first fork decoded the complete cycle"),
        ),
        patch(
            "number_compiler.sequences.comma.indexed_source_cycle."
            "source20_cycle_cut_from_blocks",
            side_effect=AssertionError("first fork used the legacy visitor"),
        ),
        patch(
            "number_compiler.sequences.comma.source_clock_observation.try_crt_clock",
            side_effect=AssertionError("first fork built the CRT clock"),
        ),
    ):
        actual = _clock(index)
    assert actual == expected
    assert actual["writer_source"] == 6_999_999_999_999
    assert actual["writer_first_stop"] == 19_999_999_999_918
    assert actual["writer_stop_steps"] == 272_381_971_405
    assert actual["writer_stop_exponent"] == 13
    assert actual["writer_fork_digit"] == 2


def test_first_receiving_round_values_and_clocks_avoid_visitor(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.comma.source_initial_action import (
        FIRST_POST_FORK_INDEX,
    )

    # The last two cuts straddle a checked sector crossing. The duration is
    # independently compared against the legacy source for this regression.
    offsets = (1, 2, 100, 10**10, 54_990_667_058, 54_990_667_059)
    monkeypatch.setenv(_FLAG, "0")
    expected = [
        (_value(FIRST_POST_FORK_INDEX + n), _clock(FIRST_POST_FORK_INDEX + n))
        for n in offsets
    ]
    monkeypatch.delenv(_FLAG)
    with (
        patch.object(
            IndexedSourceCycle,
            "clock_cycle",
            side_effect=AssertionError("receiving cut decoded the complete cycle"),
        ),
        patch(
            "number_compiler.sequences.comma.indexed_source_cycle."
            "source20_cycle_cut_from_blocks",
            side_effect=AssertionError("receiving cut used the legacy visitor"),
        ),
        patch(
            "number_compiler.sequences.comma.source_clock_observation.read_legacy_clock",
            side_effect=AssertionError("receiving clock used the legacy visitor"),
        ),
        patch(
            "number_compiler.sequences.comma.source_clock_observation.try_crt_clock",
            side_effect=AssertionError("receiving cut built the CRT clock"),
        ),
    ):
        actual = [
            (_value(FIRST_POST_FORK_INDEX + n), _clock(FIRST_POST_FORK_INDEX + n))
            for n in offsets
        ]
    assert actual == expected

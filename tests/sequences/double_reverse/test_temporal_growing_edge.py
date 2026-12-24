"""Finite conditional edge relation, independently of source admission."""

import pytest

from number_compiler.sequences.double_reverse.temporal_growing_edge import (
    CarryStream,
    finite_growing_edge,
)


def digits(text: str) -> bytes:
    return bytes(int(d) for d in text)


def bits(stream: CarryStream) -> str:
    return "".join(str(stream.bit(i)) for i in range(stream.length))


def test_seed1_hops_keep_compact_streams_and_exact_relation() -> None:
    start = frozenset((digits("17781568"),))
    first = finite_growing_edge(start, 16, -4, 197, max_work=5000)
    assert first.edge == -53
    assert first.states == frozenset((digits("24353944"), digits("24353946")))
    assert first.common_prefix() == digits("2435394")
    assert bits(first.left) == "01" * 49
    assert bits(first.right) == "011101" * 16 + "011"
    assert first.envelope_verified
    assert first.certified_periods == 15
    assert first.local_steps < 197
    second = finite_growing_edge(first.states, 213, first.edge, 12, max_work=5000)
    assert second.states == first.states
    assert second.edge == -56
    assert not second.envelope_verified
    assert bits(second.right) == "101011"
    assert len(second.previous_states) > 0


def test_work_refusal_and_bad_digit_validation() -> None:
    with pytest.raises(ValueError, match="work budget"):
        finite_growing_edge(frozenset((digits("17781568"),)), 16, -4, 1, max_work=0)
    with pytest.raises(ValueError, match="invalid"):
        finite_growing_edge(frozenset((b"invalid!",)), 16, -4, 1, max_work=5000)


def test_checked_envelope_is_strict_and_previous_face_is_shielded() -> None:
    entry = frozenset((digits("17781568"),))
    transient = finite_growing_edge(entry, 16, -4, 12, max_work=5000)
    assert transient.edge == -7
    assert transient.states == frozenset(map(digits, ("17781674", "17781675")))
    assert transient.common_prefix() == digits("1778167")
    envelope = transient.states | frozenset(map(digits, ("17781670", "17781671")))
    period = finite_growing_edge(envelope, 28, -7, 12, max_work=5000)
    assert period.states < envelope and len(period.states) == 3
    assert period.edge == -10
    before = finite_growing_edge(entry, 16, -4, 196, max_work=5000)
    assert before.common_prefix() == digits("1767642")
    first = finite_growing_edge(entry, 16, -4, 197, max_work=5000)
    assert first.previous_states == before.states
    assert any(run.count > 1 for run in first.right.runs)
    with pytest.raises(ValueError, match="work budget"):
        finite_growing_edge(entry, 16, -4, 197, max_work=first.work_units - 1)
    assert finite_growing_edge(entry, 16, -4, 197, max_work=first.work_units) == first


def test_free_exterior_invalidates_narrow_tap() -> None:
    entry = frozenset((digits("177815"),))
    prior = finite_growing_edge(entry, 16, -4, 14, tap=5, max_work=5000)
    assert {row[5] >= 5 for row in prior.states} == {False, True}
    with pytest.raises(ValueError, match="ambiguous"):
        finite_growing_edge(entry, 16, -4, 15, tap=5, max_work=5000)


def test_source_faces_project_existing_carries_and_remain_compact() -> None:
    entry = frozenset((digits("17781568"),))
    action = finite_growing_edge(entry, 16, -4, 197, max_work=5000, capture_faces=True)
    assert action.faces is not None
    assert action.faces.length == 197
    assert any(run.count > 1 for run in action.faces.runs)
    assert action.local_steps < 197
    frames = b"".join(run.frames * run.count for run in action.faces.runs)
    odd: list[str] = []
    even: list[str] = []
    for offset in range(197):
        frame = frames[7 * offset : 7 * offset + 7]
        (even if offset % 2 == 0 else odd).append(
            str(int(frame[3 if offset % 2 == 0 else 0] >= 5))
        )
    assert "".join(odd) == bits(action.left)
    assert "".join(even) == bits(action.right)


def test_digit_face_refuses_states_with_same_observed_bit() -> None:
    states = frozenset((digits("17781568"), digits("17781668")))
    assert finite_growing_edge(states, 16, -4, 1, max_work=100).right.length == 1
    with pytest.raises(ValueError, match="digit faces are ambiguous"):
        finite_growing_edge(states, 16, -4, 1, max_work=100, capture_faces=True)


def test_tick18_packed_tap_distinguishes_same_old_frame() -> None:
    physical = frozenset((digits("49146074"),))
    alias = frozenset((digits("49126074"),))
    first = finite_growing_edge(physical, 18, -4, 1, max_work=100, capture_faces=True)
    second = finite_growing_edge(alias, 18, -4, 1, max_work=100, capture_faces=True)
    assert first.faces is not None and second.faces is not None
    assert first.right == second.right
    assert first.faces.packed_tap(0) == 64
    assert second.faces.packed_tap(0) == 62

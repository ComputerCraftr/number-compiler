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
    assert bits(first.odd_tap) == "000001" * 16 + "00"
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

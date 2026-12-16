"""Threshold representatives preserve closure, ordering and edge budgets."""

from random import Random

import pytest

from number_compiler.sequences.double_reverse import reflected_boundary_return as owner
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture


def test_every_exterior_digit_has_its_threshold_response() -> None:
    rng = Random(1943)
    for width in (4, 7, 31, 415, 1200):
        for quiet in (0, 1):
            for _ in range(30):
                source = bytes(rng.randrange(10) for _ in range(width))
                representatives = tuple(
                    two_tick_aperture(source + bytes((edge,)), quiet, width)
                    for edge in (0, 5)
                )
                for exterior in range(10):
                    assert (
                        two_tick_aperture(source + bytes((exterior,)), quiet, width)
                        == representatives[exterior // 5]
                    )


def test_exact_and_partial_edge_groups_keep_failure_order(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def transition(source: bytes, quiet: int, width: int) -> bytes:
        assert quiet == int(source[0] < 5) and width == 3
        calls.append(source[-1])
        return bytes((6 if source[0] == 2 else 2, 7, (source[2] + 1) % 3))

    monkeypatch.setattr(owner, "two_tick_aperture", transition)
    args = (bytes((2, 7, 0)), bytes((6, 7, 0)))
    for limit in (120, 121):
        calls.clear()
        closure = owner.close_reflected_boundary(
            *args, width=1, period=4, max_states=12, max_edges=limit
        )
        assert len(closure.states) == 12 and closure.checked_edges == 120
        assert calls == [0, 5] * 12
    for limit in (40, 41, 43, 44, 45, 46, 119):
        with pytest.raises(ValueError, match="edge budget"):
            owner.close_reflected_boundary(
                *args, width=1, period=4, max_states=12, max_edges=limit
            )
    # A new state is discovered on the first edge. It must take precedence
    # over a later edge limit reached inside the five-equivalent-digit group.
    with pytest.raises(ValueError, match="state budget"):
        owner.close_reflected_boundary(
            *args, width=1, period=4, max_states=2, max_edges=41
        )

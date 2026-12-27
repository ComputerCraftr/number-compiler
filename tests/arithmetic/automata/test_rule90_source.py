"""Bounded point and window access to a Lucas masked source."""

import pytest

from number_compiler.arithmetic.automata import lucas_rank
from number_compiler.arithmetic.automata.lucas_rank import (
    MaskedFace,
    rule90_source_point,
    rule90_source_window,
)


def test_source_windows_match_literal_rows() -> None:
    row = 1
    for tick in range(32):
        face = MaskedFace(tick)
        for start in (0, 1, 7, 33):
            bits = rule90_source_window(face, start, 19, max_bits=19)
            assert bits == bytes((row >> i) & 1 for i in range(start, start + 19))
            assert tuple(bits) == tuple(
                rule90_source_point(face, i) for i in range(start, start + 19)
            )
        row ^= row << 2


def test_source_onset_matches_small_literal_masks() -> None:
    for mask in range(32):
        face = MaskedFace(mask)
        for start in range(70):
            expected = next(
                (
                    bit
                    for bit in range(start, 2 * mask + 1)
                    if rule90_source_point(face, bit)
                ),
                None,
            )
            assert lucas_rank.rule90_source_onset(face, start) == expected
    assert lucas_rank.rule90_source_onset(MaskedFace(0), 1) is None
    with pytest.raises(ValueError):
        lucas_rank.rule90_source_onset(MaskedFace(2, 1), 0)


def test_empty_source_window_does_not_visit_points(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def blocked(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("zero window visited source points")

    monkeypatch.setattr(lucas_rank, "rule90_source_point", blocked)
    assert rule90_source_window(MaskedFace(3), 9, 12, max_bits=12) == bytes(12)


def test_window_refuses_before_visiting_points(monkeypatch: pytest.MonkeyPatch) -> None:
    def blocked(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("visited points before refusing")

    monkeypatch.setattr(lucas_rank, "rule90_source_point", blocked)
    with pytest.raises(ValueError, match="budget"):
        rule90_source_window(MaskedFace(7), 0, 10**9, max_bits=8)
    with pytest.raises(ValueError, match="unshifted"):
        rule90_source_window(MaskedFace(2, 1), 0, 1, max_bits=1)
    with pytest.raises(ValueError, match="invalid"):
        rule90_source_window(MaskedFace(7), True, 1, max_bits=1)


def test_forward_fermat_labels_are_ordered_and_bounded() -> None:
    from number_compiler.arithmetic.automata.lucas_rank import iter_lucas_fermat_indices

    face = MaskedFace((1 << 9) | (1 << 4) | 1)
    assert tuple(iter_lucas_fermat_indices(face, offset=0, max_indices=3)) == (0, 4, 9)
    assert tuple(iter_lucas_fermat_indices(face, offset=1, max_indices=3)) == (1, 5, 10)
    assert (
        tuple(iter_lucas_fermat_indices(MaskedFace(0), offset=1, max_indices=0)) == ()
    )
    with pytest.raises(ValueError, match="budget exceeded"):
        iter_lucas_fermat_indices(face, offset=1, max_indices=2)
    with pytest.raises(ValueError, match="unshifted"):
        iter_lucas_fermat_indices(MaskedFace(2, 1), offset=1, max_indices=3)
    with pytest.raises(ValueError, match="offset"):
        iter_lucas_fermat_indices(face, offset=True, max_indices=3)

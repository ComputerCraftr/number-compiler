"""Source ownership and bounded refusal for the joined 2rev10 cut."""

from __future__ import annotations

import pytest

from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def test_joined_cut_refuses_unissued_or_foreign_source() -> None:
    with DoubleReverseTerm(1, 9956, max_steps=9956) as term:
        with pytest.raises(ValueError, match="completed source endpoint"):
            term.prepare_joined_cut_415()
    with DoubleReverseTerm(2, 9956, max_steps=9956) as term:
        with pytest.raises(ValueError, match="seed-1 anchor"):
            term.prepare_joined_cut_415()
    with pytest.raises(ValueError, match="source binding|disposed|closed"):
        term.prepare_joined_cut_415()

"""Input and work guards for the admitted source-cycle query owner."""

import pytest

from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm


def test_input_and_work_budget_guards() -> None:
    for index in (0, -1):
        with pytest.raises(ValueError):
            RankFreeCommaTerm(index)
    with pytest.raises(TypeError):
        RankFreeCommaTerm(True)
    owner = RankFreeCommaTerm(1, max_work=1)
    with pytest.raises(ValueError, match="max-comma-work"):
        owner.materialize()
    owner.close()
    assert owner.ledger.nodes == 0

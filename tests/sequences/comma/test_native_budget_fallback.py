"""Optional native scratch must preserve an admitted scalar decimal cut."""

from __future__ import annotations

import pytest

from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from tests.validation.runtime.comma_decimal_source_cases import CASES


class _Kernel:
    @staticmethod
    def pack_collar(*_args: object) -> int:
        raise AssertionError("native scratch was refused")

    @staticmethod
    def unpack_word(word: int) -> tuple[int, ...]:
        return tuple((word >> (4 * i)) & 15 for i in range(16))


@pytest.mark.parametrize(("start", "count"), ((0, 16), (1, 1), (1, 16)))
def test_refused_native_scratch_falls_back_within_the_source_budget(
    start: int, count: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    index, coefficient, exponent, correction = CASES[0]
    expected = str(coefficient * 10**exponent + correction)[::-1]
    owner = RankFreeCommaTerm(index, shared_cache=False)
    try:
        owner.width()
        owner.ledger.max_nodes = owner.ledger.nodes
        monkeypatch.setattr(
            "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
            lambda: _Kernel,
        )
        assert owner.read_digit_band(start, count) == tuple(
            int(expected[i]) if i < len(expected) else 0
            for i in range(start, start + count)
        )
        owner.max_work = (
            owner.ledger.counters["comma_work"]
            + owner.ledger.counters["comma_certificate_work"]
        )
        with pytest.raises(ValueError, match="work"):
            owner.read_digit_band(start, count)
    finally:
        owner.close()

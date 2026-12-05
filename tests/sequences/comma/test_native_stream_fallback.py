"""Native scratch refusals retain exact, bounded stream and render behavior."""

from __future__ import annotations

from types import SimpleNamespace
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.comma.cycle_entry_readout import ScaledEntryOffset
from number_compiler.sequences.comma.native_tile_receiver import (
    NativeTileScratchRefusal,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from tests.support.private_attributes import private_test_attribute


def _scratch_refused(*_args: object, **_kwargs: object) -> None:
    raise NativeTileScratchRefusal("optional native tile does not fit")


def _owner() -> RankFreeCommaTerm:
    owner = RankFreeCommaTerm.from_cycle_entry(
        0, ScaledEntryOffset(3, 50, -7), shared_cache=False
    )
    assert owner is not None
    return owner


def test_stream_and_render_fall_back_only_for_native_scratch() -> None:
    source = _owner()
    try:
        with patch(
            "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
            return_value=None,
        ):
            expected = source.render_decimal(max_bits=4096)
        assert expected is not None
    finally:
        source.close()

    owner = _owner()
    kernel = SimpleNamespace()
    try:
        with (
            patch.object(
                RankFreeCommaTerm,
                "_issued_entry_band",
                return_value=None,
            ),
            patch(
                "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
                return_value=kernel,
            ),
            patch.object(
                RankFreeCommaTerm,
                "_native_decimal_word",
                side_effect=_scratch_refused,
            ),
            patch.object(
                RankFreeCommaTerm,
                "_native_decimal_band",
                side_effect=_scratch_refused,
            ),
        ):
            assert owner.render_decimal(max_bits=4096) == expected
            stream = owner.iter_digits()
            assert tuple(stream) == tuple(map(int, expected[::-1]))
            assert owner.ledger.counters["comma_decimal_fallbacks"] > 0
            with pytest.raises(ValueError, match="max-output-bits"):
                owner.render_decimal(max_bits=1)
        assert private_test_attribute(owner, "_value") is None
        assert private_test_attribute(owner, "_active_streams") == 0
    finally:
        owner.close()


@pytest.mark.parametrize("error", (PermissionError, BlockContextBudgetExceeded))
def test_stream_preserves_lease_and_work_refusal(error: type[Exception]) -> None:
    owner = _owner()
    try:
        with (
            patch.object(
                RankFreeCommaTerm,
                "_issued_entry_band",
                return_value=None,
            ),
            patch(
                "number_compiler.sequences.comma.rankfree_query_owner.native_decimal_kernel",
                return_value=SimpleNamespace(),
            ),
            patch.object(
                RankFreeCommaTerm,
                "_native_decimal_band",
                side_effect=error("required authority refused"),
            ),
            patch.object(owner, "_read_affine_band", side_effect=AssertionError),
        ):
            stream = owner.iter_digits()
            with pytest.raises(error, match="required authority"):
                next(stream)
            stream.close()
        assert private_test_attribute(owner, "_active_streams") == 0
    finally:
        owner.close()

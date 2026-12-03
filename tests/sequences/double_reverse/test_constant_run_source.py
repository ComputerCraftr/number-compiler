"""A constant grammar can issue its exact reflected product before child folds."""

from typing import Never

import pytest

from number_compiler.arithmetic.automata.slp import BimachineSLPProjector
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def _forbid(*_args: object, **_kwargs: object) -> Never:
    pytest.fail("a constant source opened the decimal transducer")


@pytest.mark.parametrize("digit", range(1, 10))
@pytest.mark.parametrize("width", (64, 128))
def test_constant_source_uses_bounded_carry_and_preserves_physical_output(
    digit: int, width: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = int(str(digit) * width)
    # Uniform source is an equal-child DAG, so this is also its literal reverse.
    expected = 2 * seed
    with DoubleReverseTerm(seed, 1, max_state_bits=1024) as term:
        monkeypatch.setattr(BimachineSLPProjector, "forward", _forbid)
        monkeypatch.setattr(BimachineSLPProjector, "apply", _forbid)
        assert term.materialize(max_bits=1024) == expected
        counters = term.metrics()
        assert counters["double_reverse_constant_run_applications"] == 1
        assert 1 <= counters["double_reverse_constant_run_carry_evaluations"] <= 2
        assert counters["double_reverse_spatial_transducer_applications"] == 0
        if digit == 5:
            assert term.digit(0) == 0


def test_different_source_digit_uses_the_exact_transducer(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.double_reverse import constant_source

    seed = int("3" * 32 + "4" + "3" * 31)
    monkeypatch.setattr(constant_source, "constant_run", _forbid)
    with DoubleReverseTerm(seed, 1, max_state_bits=1024) as term:
        assert term.materialize(max_bits=1024) == 2 * int(str(seed)[::-1])
        assert term.metrics()["double_reverse_spatial_transducer_applications"] == 1
        assert term.metrics().get("double_reverse_constant_run_applications", 0) == 0


def test_constant_source_refuses_a_tight_result_bit_budget() -> None:
    seed = int("9" * 64)
    with DoubleReverseTerm(seed, 1, max_state_bits=seed.bit_length()) as term:
        with pytest.raises(BlockContextBudgetExceeded, match="state exceeds"):
            term.materialize(max_bits=seed.bit_length())
        assert term.metrics().get("double_reverse_constant_run_applications", 0) == 0


def test_constant_source_checks_projector_epoch_before_reuse(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def changed(_self: BimachineSLPProjector, _root: int) -> None:
        raise RuntimeError("changed projector binding")

    seed = int("3" * 64)
    with DoubleReverseTerm(seed, 1, max_state_bits=1024) as term:
        monkeypatch.setattr(BimachineSLPProjector, "cached_application", changed)
        with pytest.raises(RuntimeError, match="changed projector binding"):
            term.materialize(max_bits=1024)

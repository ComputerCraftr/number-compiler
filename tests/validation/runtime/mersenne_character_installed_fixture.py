"""Exercise the installed decision and supplied-fold API outside the source tree."""

from unittest.mock import call, patch

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.carry.signed_weighted_carry import WideSignedCarryAction
from number_compiler.sequences.power_numbers import mersenne_character
from number_compiler.sequences.power_numbers.numbers import MersenneNumberSpec
from number_compiler.sequences.power_numbers.signed_terminal_halo import (
    SignedFoldBirthWindow,
)


def check_certificate() -> None:
    compiler = CanonicalSequenceCompiler()
    result = compiler.resolve_special_theorem("mersenne", 11)
    assert result.primality is not None
    assert result.primality.status == "composite"
    assert result.primality.method == "mersenne-norm-one-character"
    assert result.factor_witness is None
    work = result.primality.character_replay
    assert work is not None and (work.multiplicative_rows, work.quadratic_products) == (
        28,
        53,
    )
    assert compiler.resolve_special_theorem("mersenne", 11) is result
    payload = mersenne_character.read_certificate(mersenne_character.ASSET, 4096)
    assert payload is not None
    with patch.object(
        mersenne_character, "read_certificate", return_value=payload + b" "
    ):
        refused = CanonicalSequenceCompiler().resolve_special_theorem("mersenne", 11)
        assert refused.primality is not None and refused.primality.status == "unknown"
        assert (
            refused.primality.character_replay is None
            and refused.factor_witness is None
        )


def check_supplied_fold() -> None:
    spec = MersenneNumberSpec(64)
    arena = SLPArena()
    source = arena.word((3, 1, -2, 0, 4, 2, 0, 0) * 8)
    action = WideSignedCarryAction(arena, source, sign=1)
    rows = action.demand(tuple(range(64)))
    carries = tuple(row[2] for row in rows) + (action.carry_at(64),)
    digits = tuple(row[1] for row in rows)
    births = tuple(carries[i] - 2 * carries[i + 1] for i in range(64))
    parity = sum((birth & 1) << i for i, birth in enumerate(births))
    reference = SignedFoldBirthWindow(1, 64, 0, parity, parity, carries, digits, births)
    with (
        patch.object(action, "_prefix", wraps=action._prefix) as prefix,
        patch.object(action, "demand", side_effect=AssertionError("old point path")),
        patch.object(
            MersenneNumberSpec, "materialize", side_effect=AssertionError("endpoint")
        ),
    ):
        result = spec.project_signed_fold_birth_window(action, length=64)
        assert result == reference
        assert result.h5 == reference.h5
        assert result.first_halo_carries == reference.first_halo_carries
        assert result.carries[0] == result.carries[-1] == action.c0
        assert prefix.call_args_list == [call(0)]

    block = MersenneNumberSpec(1 << 16).power_stable_unwrapped_inner_halo(2, 8)
    assert block.single_output.carry == (-1, -1, 0, 0, 0)
    assert block.last_four_halo == (block.single_output.carry,) * 4


if __name__ == "__main__":
    check_certificate()
    check_supplied_fold()

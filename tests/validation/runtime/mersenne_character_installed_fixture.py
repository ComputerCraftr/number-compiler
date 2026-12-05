"""Exercise the installed decision and supplied-fold API outside the source tree."""

from unittest.mock import call, patch

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.carry.signed_weighted_carry import WideSignedCarryAction
from number_compiler.sequences.power_numbers import mersenne_character, source_matrix
from number_compiler.sequences.power_numbers.numbers import (
    FermatNumberSpec,
    MersenneNumberSpec,
)
from number_compiler.sequences.power_numbers.projected_character import (
    read_certificate,
)
from number_compiler.sequences.power_numbers.signed_fold import (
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
    payload = read_certificate(mersenne_character.ASSET, 4096)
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


def _literal_fold(
    coefficients: tuple[int, ...], sign: int, start: int
) -> SignedFoldBirthWindow:
    width = len(coefficients)
    radix = 1 << width
    modulus = radix - sign
    raw = sum(value << i for i, value in enumerate(coefficients))
    residue = raw % modulus
    if sign == -1 and residue == radix:
        residue = -1
        digits = (-1,) + (0,) * (width - 1)
    else:
        digits = tuple((residue >> i) & 1 for i in range(width))
    initial = sign * ((raw - residue) // modulus)
    difference = tuple(a - d for a, d in zip(coefficients, digits, strict=True))
    carries = tuple(
        (initial + sum(difference[i] << i for i in range(boundary))) >> boundary
        for boundary in range(start, width + 1)
    )
    births = tuple(a - 2 * b for a, b in zip(carries[:-1], carries[1:], strict=True))
    parity = sum((birth & 1) << i for i, birth in enumerate(births))
    return SignedFoldBirthWindow(
        sign, width, start, parity, parity, carries, digits[start:], births
    )


def _check_fold_window(
    spec: FermatNumberSpec | MersenneNumberSpec,
    coefficients: tuple[int, ...],
    sign: int,
    start: int,
) -> None:
    arena = SLPArena()
    source = arena.word(coefficients)
    action = WideSignedCarryAction(arena, source, sign=sign)
    reference = _literal_fold(coefficients, sign, start)
    original_prefix: object = object.__getattribute__(action, "_prefix")
    assert callable(original_prefix)
    with (
        patch.object(action, "_prefix", wraps=original_prefix) as prefix,
        patch.object(action, "demand", side_effect=AssertionError("old point path")),
        patch.object(type(spec), "materialize", side_effect=AssertionError("endpoint")),
        patch.object(
            SLPArena, "materialize", side_effect=AssertionError("expanded fold")
        ),
    ):
        result = spec.project_signed_fold_birth_window(
            action, start=start, length=len(coefficients) - start
        )
        assert result == reference
        assert result.h5 == reference.h5
        assert result.first_halo_carries == reference.first_halo_carries
        assert result.carries[-1] == sign * action.c0
        assert prefix.call_args_list == [call(start)]


def check_supplied_fold() -> None:
    coefficients = (3, 1, -2, 0, 4, 2, 0, 0) * 8
    _check_fold_window(MersenneNumberSpec(64), coefficients, 1, 0)
    _check_fold_window(FermatNumberSpec(6), coefficients, -1, 5)
    _check_fold_window(FermatNumberSpec(6), (0,) * 63 + (2,), -1, 0)


def check_unwrapped_ports() -> None:
    with (
        patch.object(
            source_matrix, "source_residue", side_effect=AssertionError("source replay")
        ),
        patch.object(
            FermatNumberSpec, "materialize", side_effect=AssertionError("endpoint")
        ),
        patch.object(
            MersenneNumberSpec, "materialize", side_effect=AssertionError("endpoint")
        ),
    ):
        fermat = FermatNumberSpec(10**9).power_stable_unwrapped_radix_port(4, 8)
        mersenne = MersenneNumberSpec(1 << 16).power_stable_unwrapped_radix_port(2, 8)
        assert fermat.single_output.source_prefix == pow(3, 16, 64) == 1
        assert mersenne.single_output.source_prefix == ((4**2 - 2) ** 2 - 2) % 64 == 2
        assert fermat.last_four_carry_ports == ((0, 0, 0, 0, 0),) * 4
        assert mersenne.last_four_carry_ports == ((-1, -1, 0, 0, 0),) * 4


if __name__ == "__main__":
    check_certificate()
    check_supplied_fold()
    check_unwrapped_ports()

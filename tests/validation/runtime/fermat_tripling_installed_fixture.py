"""Check installed source admission, replay guards, and certificate mutation."""

from importlib.util import find_spec
from unittest.mock import patch

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.sequences.power_numbers import fermat_tripling_source


def check_source() -> None:
    index, level = 8, 255
    width = 1 << index
    modulus = (1 << width) + 1
    original_pow = pow
    modular_powers = 0
    source = original_pow(3, 1 << level, modulus)

    def reject_source_replay(base: int, exponent: int, modulus: int) -> int:
        nonlocal modular_powers
        modular_powers += 1
        if exponent > 4096:
            raise AssertionError("source exponent replay")
        return original_pow(base, exponent, modulus)

    with (
        patch("builtins.pow", side_effect=reject_source_replay),
        patch.object(
            SLPArena, "materialize", side_effect=AssertionError("SLP materialize")
        ),
        patch.object(
            SLPArena, "reachable", side_effect=AssertionError("SLP traversal")
        ),
    ):
        for steps in (4095, 4096):
            product = source * 3**steps
            issued = fermat_tripling_source.issue_tripling_projection(
                index, level, steps, wrap_bits=32
            )
            assert issued.producer_verified
            assert issued.source_residue == source
            assert issued.endpoint_residue == product % modulus
            assert issued.canonical_source_wrap == (product // modulus) % (1 << 32)

    assert modular_powers <= 64

    with patch.object(fermat_tripling_source, "read_certificate", return_value=b"{}"):
        try:
            fermat_tripling_source.issue_tripling_projection(index, level, 1)
        except ValueError:
            pass
        else:
            raise AssertionError("mutated proof export was accepted")

    assert (
        find_spec("number_compiler.sequences.power_numbers.fermat_negacyclic_halo")
        is None
    )


if __name__ == "__main__":
    check_source()

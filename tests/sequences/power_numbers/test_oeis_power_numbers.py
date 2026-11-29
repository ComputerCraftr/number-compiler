"""Independent OEIS controls for the public Fermat and Mersenne sources."""

from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import FermatTermQuery, MersenneTermQuery
from number_compiler.sequences.power_numbers.certificate import (
    mersenne_depth_certificate,
)
from tests.support.oeis import oeis_rows


def test_fermat_values_match_the_oeis_finite_slice() -> None:
    compiler = NumberCompiler()
    for index, expected in oeis_rows("A000215"):
        assert compiler.nth(FermatTermQuery(index)) == expected


def test_mersenne_values_match_the_oeis_exponent_clock() -> None:
    compiler = NumberCompiler()
    for exponent, expected in oeis_rows("A000225"):
        if exponent == 0:
            # The production Mersenne source admits positive exponents only.
            continue
        assert compiler.nth(MersenneTermQuery(exponent)) == expected


def test_small_mersenne_prime_controls_preserve_the_oeis_rank_pairing() -> None:
    compiler = NumberCompiler()
    exponents = oeis_rows("A000043")
    values = oeis_rows("A000668")
    assert tuple(rank for rank, _ in exponents) == tuple(rank for rank, _ in values)
    for (_, exponent), (_, expected) in zip(exponents, values, strict=True):
        assert compiler.nth(MersenneTermQuery(exponent)) == expected

    # These are the small positive cases whose source certificates are decided.
    for _, exponent in exponents[:4]:
        assert mersenne_depth_certificate(exponent).status == "prime"

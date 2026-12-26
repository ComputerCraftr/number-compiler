"""Exact rational CLI and API entry for supported reversal families."""

import json
from fractions import Fraction

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.family_identity import FamilyId


@pytest.mark.parametrize(
    ("family", "seed", "expected"),
    (
        (FamilyId.DOUBLE_REVERSE, Fraction(1, 7), Fraction(37, 65)),
        (FamilyId.FIVE_REVERSE, Fraction(1, 7), Fraction(457, 182)),
        (FamilyId.FIVE_REVERSE, Fraction(1, 2), Fraction(26)),
        (FamilyId.TWO_REVERSE_SIX, Fraction(1, 7), Fraction(5, 21)),
        (FamilyId.THREE_REVERSE_SIX, Fraction(1, 7), Fraction(2, 7)),
        (FamilyId.THREE_REVERSE_SIX, Fraction(1, 2), Fraction(19, 2)),
        (FamilyId.TWO_REVERSE_FOURTEEN, Fraction(1, 7), Fraction(4, 7)),
    ),
)
def test_rational_family_cli_and_api(
    family: FamilyId,
    seed: Fraction,
    expected: Fraction,
    capsys: pytest.CaptureFixture[str],
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse(seed, 2, family) == expected
    assert (
        main(
            [family.value, "--seed", str(seed), "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == family.value
    assert packet["value"] == str(expected)


@pytest.mark.parametrize("family", ("5rev10", "2rev6", "3rev6", "2rev14"))
def test_rational_refusals_and_integer_owner(
    family: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main([family, "--seed", "1/7", "--nth", "1"], shared_cache=False) == 2
    assert (
        main(
            [family, "--seed", "1/7", "--nth", "2", "--max-steps", "1"],
            shared_cache=False,
        )
        == 2
    )
    assert (
        main(
            [family, "--seed", "1/7", "--nth", "2", "--max-state-bits", "2"],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()
    root = [family, "--seed", "root(3,2)", "--nth", "2"]
    assert main(root, shared_cache=False) == 2
    assert (
        "requires --spatial-band-start and --spatial-band-count"
        in capsys.readouterr().err
    )
    flags = [
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "8",
        "--format",
        "json",
    ]
    assert main([*root, *flags], shared_cache=False) == 0
    band = json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"]
    assert band["start"] == 0 and len(band["digits"]) == 8
    assert main([family, "--seed", "1", "--nth", "0"], shared_cache=False) == 0
    assert capsys.readouterr().out.strip().endswith("1")


def test_repeating_source_tampering_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.double_reverse import rational

    def bad_digit(_r: int, _d: int) -> tuple[int, int]:
        return 9, 0

    monkeypatch.setattr(rational, "_decimal_step_proposal", bad_digit)
    with pytest.raises(ValueError, match="source digit proposal"):
        NumberCompiler(shared_cache=False).nth_rational_reverse_add(Fraction(8, 7), 1)
    with pytest.raises(ValueError, match="source digit proposal"):
        NumberCompiler(shared_cache=False).nth_rational_reverse(
            Fraction(1, 7), 2, FamilyId.FIVE_REVERSE
        )


def test_generic_radix_parameters_require_exact_integers() -> None:
    from number_compiler.sequences.double_reverse.rational import (
        radix_scale,
        require_radix_domain,
    )

    for radix, multiplier in ((10.0, 2), (10, 2.0), (True, 2)):
        with pytest.raises((TypeError, ValueError)):
            require_radix_domain(radix, multiplier)  # type: ignore[arg-type]
    for radix, bits in ((10.0, 128), (10, 128.0), (True, 128)):
        with pytest.raises((TypeError, ValueError)):
            radix_scale(radix, 1, bits)  # type: ignore[arg-type]

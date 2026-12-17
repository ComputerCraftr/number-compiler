"""The octal Hermite CLI consumes an authenticated physical output action."""

import json
from typing import Never

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.xor_rev8.spatial_rows import SpatialOctalWord
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step
from tests.support.assertions import assert_json_budget_refusal


def _literal_jet(value: int, start: int, count: int) -> list[int]:
    digits = [(value >> (3 * i)) & 7 for i in range(start, start + count)]
    return [
        sum((-1) ** i * digit for i, digit in enumerate(digits)) % 16,
        sum(i * (-1) ** (i - 1) * digit for i, digit in enumerate(digits) if i) % 16,
    ]


@pytest.mark.parametrize("multiplier", (2, 3))
def test_cli_consumes_compressed_physical_action_before_digit_readout(
    multiplier: int, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    seed = int("17" + "0" * 600 + "6300", 8)
    value = xor_oct_step(xor_oct_step(seed, multiplier), multiplier)
    start, count = 100, 256

    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("Hermite route replayed a row or decoded the selected output")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL", "1")
    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    monkeypatch.setattr(SpatialOctalWord, "band", forbidden)
    assert (
        main(
            [
                f"xor{multiplier}rev8",
                "--seed",
                str(seed),
                "--nth",
                "2",
                "--no-value",
                "--info",
                "spatial.hermite",
                "--info",
                "metrics",
                "--spatial-band-start",
                str(start),
                "--spatial-band-count",
                str(count),
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    result = packet["info"]["spatial.hermite"]
    assert result["coefficients"] == _literal_jet(value, start, count)
    assert (result["coordinate"], result["modulus"], result["order"]) == (
        "z=y-1",
        16,
        "units-first",
    )
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["spatial_hermite_powered_repeats"] > 0
    assert work["spatial_hermite_summary_nodes"] < count
    assert "spatial_band_digits" not in work and "literal_steps" not in work


@pytest.mark.parametrize(("seed", "index", "multiplier"), ((1, 200, 2), (3, 1, 3)))
def test_cli_padded_or_uncertified_fallback_is_explicit(
    seed: int, index: int, multiplier: int, capsys: pytest.CaptureFixture[str]
) -> None:
    result = main(
        [
            f"xor{multiplier}rev8",
            "--seed",
            str(seed),
            "--nth",
            str(index),
            "--no-value",
            "--info",
            "spatial.hermite",
            "--spatial-band-count",
            "4",
            "--format",
            "json",
        ]
    )
    if multiplier == 3:
        assert result == 2
        assert_json_budget_refusal(capsys, "no source-issued spatial action")
    else:
        assert result == 0
        row = json.loads(capsys.readouterr().out)["info"]["spatial.hermite"]
        value = seed
        for _ in range(index):
            value = xor_oct_step(value, multiplier)
        assert row["coefficients"] == _literal_jet(value, 0, 4)


def test_translating_pointed_jet_without_digit_band(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.query_types import Xor3Rev8TermQuery
    from number_compiler.sequences.xor_rev8.translation import TranslationSource

    index = 10**100 + 2
    term = XorRev8Term(Xor3Rev8TermQuery(index, seed=1), None, None)
    high = (index - 3) // 2 + 1

    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("opened translating digit band")

    monkeypatch.setattr(TranslationSource, "band", forbidden)
    assert term.read_hermite_band(0, 4096) == (3, 0)
    assert term.read_hermite_band(high - 2, 4096) == (1, 14)
    assert term.resource_ledger.counters["xor_rev8_source_hermite_calls"] == 2

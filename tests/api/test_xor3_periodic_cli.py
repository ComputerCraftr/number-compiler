"""Public xor3 observation uses the admitted physical two-cycle."""

import json
from typing import Never

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.support.assertions import assert_json_budget_refusal


@pytest.mark.parametrize("word", ("122353", "1223530", "122025253353"))
def test_cli_periodic_width_skips_temporal_stepping(
    word: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    seed = int(word, 8)
    result = seed ^ (3 * int(word[::-1], 8))

    def forbid(*args: object, **kwargs: object) -> Never:
        pytest.fail("issued two-cycle reopened physical rows")

    monkeypatch.setattr(XorRev8Term, "_literal", forbid)
    count = len(format(result, "o"))
    assert (
        main(
            [
                "xor3rev8",
                "--seed",
                str(seed),
                "--nth",
                "9999999999999999999999",
                "--no-value",
                "--max-fallback-steps",
                "0",
                "--info",
                "spatial.digit-band",
                "--info",
                "metrics",
                "--spatial-band-count",
                str(count),
                "--format",
                "json",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    assert info["spatial.digit-band"]["digits"] == format(result, "o")[::-1]
    work = dict(info["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"])
    assert work["periodic_admissions"] == 1
    assert "literal_steps" not in work


def test_cli_periodic_width_respects_intermediate_state_limit(
    capsys: pytest.CaptureFixture[str],
) -> None:
    seed = int("122353", 8)
    code = main(
        [
            "xor3rev8",
            "--seed",
            str(seed),
            "--nth",
            "32",
            "--no-value",
            "--max-fallback-steps",
            "0",
            "--max-state-bits",
            str(seed.bit_length()),
            "--info",
            "spatial.digit-band",
            "--format",
            "json",
        ]
    )
    assert code == 2
    assert_json_budget_refusal(capsys, "max-fallback-steps")

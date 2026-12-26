"""Real reversal bands share CLI selectors without changing their coordinates."""

import json

import pytest

from number_compiler.api.cli import main


@pytest.mark.parametrize("family", ["2rev10", "5rev10", "2rev6", "3rev6", "2rev14"])
@pytest.mark.parametrize("seed", ["sqrt(2)", "120+pi"])
def test_real_spatial_band_cli(
    family: str, seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = [family, "--seed", seed, "--nth", "2", "--format", "json"]
    assert (
        main(
            args + ["--spatial-band-start", "0", "--spatial-band-count", "3"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    band = packet["info"]["spatial.digit-band"]
    assert band["start"] == 0
    assert band["coordinate"] == "radix_relative_left_to_right"
    assert len(band["digits"]) == 3
    if family != "2rev10":
        assert (
            main(
                args + ["--root-band-start", "0", "--root-band-count", "3"],
                shared_cache=False,
            )
            == 0
        )
        assert json.loads(capsys.readouterr().out) == packet


@pytest.mark.parametrize(
    "family,extra",
    [
        ("2rev10", ["--spatial-band-start", "0"]),
        ("5rev10", ["--root-band-start", "0", "--spatial-band-count", "3"]),
        ("2rev6", ["--spatial-band-start", "0"]),
        ("5rev10", ["--info", "spatial.digit-band", "--spatial-band-start", "0"]),
    ],
)
def test_real_band_rejects_incomplete_or_mixed(
    family: str, extra: list[str], capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main([family, "--seed", "sqrt(2)", "--nth", "2", *extra], shared_cache=False)
        != 0
    )
    assert capsys.readouterr().err


def test_unused_integer_band_and_hidden_alias(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                "2rev6",
                "--seed",
                "2",
                "--nth",
                "2",
                "--spatial-band-start",
                "0",
                "--spatial-band-count",
                "3",
            ],
            shared_cache=False,
        )
        != 0
    )
    capsys.readouterr()
    with pytest.raises(SystemExit) as exc:
        main(["5rev10", "--help"], shared_cache=False)
    assert exc.value.code == 0
    help_text = capsys.readouterr().out
    assert "--spatial-band-start" in help_text
    assert "--root-band-start" not in help_text

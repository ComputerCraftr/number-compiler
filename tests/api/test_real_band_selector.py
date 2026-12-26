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


@pytest.mark.parametrize("family", ["xor2rev8", "xor3rev8"])
@pytest.mark.parametrize("seed", ["1/7", "sqrt(2)", "120+pi"])
@pytest.mark.parametrize("start", [-2, 0, 2])
def test_xor_real_spatial_and_legacy_windows_agree(
    family: str, seed: str, start: int, capsys: pytest.CaptureFixture[str]
) -> None:
    count = 5
    base = [family, "--seed", seed, "--nth", "2", "--format", "json"]
    spatial = ["--spatial-band-start", str(start), "--spatial-band-count", str(count)]
    assert main([*base, *spatial], shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    band = packet["info"]["spatial.digit-band"]
    assert band["start"] == start
    assert band["coordinate"] == "radix_relative_left_to_right"
    assert packet["output_base"] == 8
    assert (
        main([*base, "--info", "spatial.digit-band", *spatial], shared_cache=False) == 0
    )
    assert json.loads(capsys.readouterr().out) == packet
    exponent = -(start + count - 1)
    assert (
        main(
            [
                *base,
                "--xor-real-band-start",
                str(exponent),
                "--xor-real-band-count",
                str(count),
            ],
            shared_cache=False,
        )
        == 0
    )
    legacy = json.loads(capsys.readouterr().out)
    assert set(legacy) == {
        "family",
        "scope",
        "integer_width",
        "start_exponent",
        "digits",
        "carry_refinement_digits",
        "full_real_scalar_proved",
        "finite_high_support_proved",
    }
    assert legacy["start_exponent"] == exponent
    assert legacy["full_real_scalar_proved"] is False
    assert legacy["finite_high_support_proved"] is False
    assert band["digits"] == list(reversed(legacy["digits"]))


@pytest.mark.parametrize(
    "extra",
    [
        ["--spatial-band-start", "0"],
        ["--spatial-band-count", "2"],
        [
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "2",
            "--xor-real-band-start",
            "0",
        ],
        [
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "2",
            "--xor-cut-places",
            "2",
        ],
        ["--info", "metrics", "--spatial-band-start", "0", "--spatial-band-count", "2"],
        ["--spatial-band-start", "0", "--spatial-band-count", "129"],
        [
            "--spatial-band-start",
            "-8",
            "--spatial-band-count",
            "2",
            "--max-index-bits",
            "3",
        ],
        [
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "3",
            "--max-output-bits",
            "8",
        ],
        [
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "2",
            "--xor-max-cut-work",
            "1",
        ],
    ],
)
def test_xor_real_spatial_refuses_conflicts_and_bounds(
    extra: list[str], capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            ["xor2rev8", "--seed", "sqrt(2)", "--nth", "2", "--format", "json", *extra],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()


def test_xor_real_spatial_requires_two_ticks_and_preserves_tail_guard(
    capsys: pytest.CaptureFixture[str],
) -> None:
    band = ["--spatial-band-start", "0", "--spatial-band-count", "2"]
    assert (
        main(
            ["xor2rev8", "--seed", "sqrt(2)", "--nth", "3", "--format", "json", *band],
            shared_cache=False,
        )
        == 2
    )
    capsys.readouterr()
    # The band ends at exponent -8. One digit leaves two possible
    # incoming carries there, and the second resolves the ambiguity.
    query = [
        "xor3rev8",
        "--seed",
        "120+pi",
        "--nth",
        "2",
        "--format",
        "json",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "9",
        "--xor-tail-limit",
    ]
    assert main([*query, "1"], shared_cache=False) == 2
    refusal = json.loads(capsys.readouterr().out)
    assert refusal["status"] == "budget_exhausted"
    assert "lower carry" in refusal["error"]["message"]
    assert main([*query, "2"], shared_cache=False) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["info"]["spatial.digit-band"]["digits"] == [7, 4, 0, 0, 6, 5, 6, 6, 0]


@pytest.mark.parametrize("seed,unit", [("phi", 5), ("e", 2)])
def test_affine_and_factorial_unit_only(
    seed: str, unit: int, capsys: pytest.CaptureFixture[str]
) -> None:
    base = [
        "xor2rev8",
        "--seed",
        seed,
        "--nth",
        "2",
        "--format",
        "json",
        "--max-state-bits",
    ]
    for prefix in ("spatial", "xor-real"):
        band = [f"--{prefix}-band-start", "0", f"--{prefix}-band-count", "1"]
        assert main([*base, "40", *band], shared_cache=False) == 0
        packet = json.loads(capsys.readouterr().out)
        view = packet["info"]["spatial.digit-band"] if prefix == "spatial" else packet
        assert view["digits"] == [unit]
        assert main([*base, "2", *band], shared_cache=False) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"

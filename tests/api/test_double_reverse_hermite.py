"""The joined CLI refuses unsupported geometry before opening a source."""

import json
from typing import Never

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def test_uncovered_joined_band_does_not_build_a_source(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        pytest.fail("uncovered geometry opened the source")

    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", forbidden)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                "1",
                "--no-value",
                "--format",
                "json",
                "--info",
                "spatial.hermite",
                "--spatial-band-start",
                "1170",
            ]
        )
        == 3
    )
    output = json.loads(capsys.readouterr().out)
    assert output["info"]["spatial.hermite"]["status"] == "unavailable"


def test_small_source_refuses_missing_collar(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        pytest.fail("undersized source opened its endpoint")

    monkeypatch.setattr(DoubleReverseTerm, "prepare_endpoint", forbidden)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                "1",
                "--no-value",
                "--format",
                "json",
                "--info",
                "spatial.hermite",
                "--spatial-band-start",
                "1169",
            ]
        )
        == 3
    )
    output = json.loads(capsys.readouterr().out)
    assert (
        output["info"]["spatial.hermite"]["reason"]
        == "source lacks a complete joined collar"
    )

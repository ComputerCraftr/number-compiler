"""Public fixed-cut temporal CF packet and source-admission controls."""

from __future__ import annotations

import json
from collections.abc import Mapping

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from tests.support.mahler_harmonic_reference import mapping

_BASE = ["antihydra", "--nth", "0", "--no-value", "--format", "json"]
_CF = ["--info", "arithmetic.continued-fraction"]


def _packet(output: str) -> Mapping[object, object]:
    response: object = json.loads(output)
    return mapping(mapping(mapping(response)["info"])["arithmetic.continued-fraction"])


@pytest.mark.parametrize("modulus,group_exponent", [(5, 60), (25, 300)])
def test_temporal_band_identity_is_public_and_source_independent(
    modulus: int,
    group_exponent: int,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("identity path opened a source or projected a term")

    monkeypatch.setattr(temporal, "pow", forbidden, raising=False)
    monkeypatch.setattr(NumberCompiler, "project", forbidden)
    rows = group_exponent * 4 * 10**80
    assert (
        main(
            [
                *_BASE,
                *_CF,
                "--continued-fraction-temporal-band",
                f"11,4,3,{rows}",
                "--modulus",
                str(modulus),
                "--max-observer-terms",
                "0",
            ]
        )
        == 0
    )
    packet = _packet(capsys.readouterr().out)
    assert packet["matrix"] == [[1, 0], [0, 1]]
    assert packet["rows"] == rows
    assert packet["work"] == {"rows": 0, "digits": 0, "matrix_joins": 0}
    assert packet["authority_scope"] == "fixed-width-padded-temporal-band-modular"


def test_temporal_band_preserves_padded_digits_and_refuses_before_work(
    capsys: pytest.CaptureFixture[str],
) -> None:
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        "4,4,2,2",
        "--modulus",
        "25",
        "--max-observer-terms",
    ]
    assert main([*flags, "4"]) == 0
    packet = _packet(capsys.readouterr().out)
    assert packet["matrix"] == [[24, 8], [15, 4]]
    assert packet["work"] == {"rows": 2, "digits": 4, "matrix_joins": 4}
    assert main([*flags, "3"]) == 3
    refused = _packet(capsys.readouterr().out)
    assert refused["status"] == "unavailable"
    assert refused["work"] == {"rows": 0, "digits": 0, "matrix_joins": 0}


@pytest.mark.parametrize(
    "flags",
    [
        ["--continued-fraction-temporal-band", "4,4,1,2"],
        ["--continued-fraction-temporal-band", "4,4,1,2", "--modulus", "7"],
        [
            "--continued-fraction-temporal-band",
            "4,4,1,2",
            "--modulus",
            "5",
            "--safety-horizon",
            "4",
        ],
        [
            "--continued-fraction-temporal-band",
            "4,4,1,2",
            "--modulus",
            "5",
            "--continued-fraction-band",
            "4,4,1,1",
        ],
        ["--continued-fraction-temporal-band", "4,4,1", "--modulus", "5"],
        ["--continued-fraction-temporal-band", "3,4,1,2", "--modulus", "5"],
        ["--safety-horizon", "0", "--modulus", "5"],
        ["--safety-horizon", "0", "--max-observer-terms", "1"],
        ["--continued-fraction-band", "4,4,1,1", "--modulus", "5"],
        ["--continued-fraction-band", "4,4,1,1", "--max-observer-terms", "1"],
    ],
)
def test_temporal_band_rejects_invalid_options_before_projection(
    flags: list[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("invalid temporal request reached term projection")

    monkeypatch.setattr(NumberCompiler, "project", forbidden)
    try:
        result = main([*_BASE, *_CF, *flags])
    except SystemExit as error:
        assert error.code == 2
        return
    assert result == 2


@pytest.mark.parametrize(
    "other_info,option,value",
    [
        ("arithmetic.modular", "--modulus", "5"),
        ("temporal.diagonal-carry", "--max-observer-terms", "1"),
    ],
)
def test_exact_band_allows_options_used_by_other_demands(
    other_info: str, option: str, value: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    def reached(*_args: object, **_kwargs: object) -> None:
        raise RuntimeError("projection reached")

    monkeypatch.setattr(NumberCompiler, "project", reached)
    with pytest.raises(RuntimeError, match="projection reached"):
        main(
            [
                *_BASE,
                *_CF,
                "--continued-fraction-band",
                "4,4,1,1",
                "--info",
                other_info,
                option,
                value,
            ]
        )

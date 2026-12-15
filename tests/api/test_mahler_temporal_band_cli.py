"""Public fixed-cut temporal CF packet and source-admission controls."""

from __future__ import annotations

import json
from collections.abc import Mapping

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from tests.sequences.antihydra.support.mahler_harmonic_reference import mapping

_BASE = ["antihydra", "--nth", "0", "--no-value", "--format", "json"]
_CF = ["--info", "arithmetic.continued-fraction"]


def _packet(output: str) -> Mapping[object, object]:
    response: object = json.loads(output)
    return mapping(mapping(mapping(response)["info"])["arithmetic.continued-fraction"])


def _assert_refusal(output: str) -> None:
    packet = _packet(output)
    assert packet["status"] == "unavailable"
    assert packet["work"] == {
        "rows": 0,
        "digits": 0,
        "digit_folds": 0,
        "matrix_joins": 0,
    }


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
    assert packet["work"] == {
        "rows": 0,
        "digits": 0,
        "digit_folds": 0,
        "matrix_joins": 0,
    }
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
    assert packet["work"] == {
        "rows": 2,
        "digits": 4,
        "digit_folds": 4,
        "matrix_joins": 0,
    }
    assert main([*flags, "3"]) == 3
    _assert_refusal(capsys.readouterr().out)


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


def test_temporal_band_mod5_reuses_half_period_at_live_cut(
    capsys: pytest.CaptureFixture[str],
) -> None:
    exponent, cut, rows = 13, 13, 3000
    a, b, c, d = 1, 0, 0, 1
    for offset in range(rows):
        digit = pow(5, exponent + offset, 10**cut) // 10 ** (cut - 1)
        a, b, c, d = ((a * (digit + 1) + b) % 5, a, (c * (digit + 1) + d) % 5, c)
    assert (
        main(
            [
                *_BASE,
                *_CF,
                "--continued-fraction-temporal-band",
                f"{exponent},{cut},1,{rows}",
                "--modulus",
                "5",
                "--max-observer-terms",
                "3000",
            ]
        )
        == 0
    )
    packet = _packet(capsys.readouterr().out)
    assert packet["matrix"] == [[a, b], [c, d]]
    work = mapping(packet["work"])
    assert work["rows"] == 1024
    assert work["digits"] == 1024


def test_temporal_band_mod5_half_period_respects_work_budget(
    capsys: pytest.CaptureFixture[str],
) -> None:
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        "13,13,1,3000",
        "--modulus",
        "5",
        "--max-observer-terms",
    ]
    assert main([*flags, "1023"]) == 3
    _assert_refusal(capsys.readouterr().out)
    assert main([*flags, "1024"]) == 0
    admitted = _packet(capsys.readouterr().out)
    assert admitted["status"] == "available"
    assert mapping(admitted["work"])["digits"] == 1024


def test_temporal_band_mod5_cut18_refusal_and_inverse_suffix(
    capsys: pytest.CaptureFixture[str],
) -> None:
    cut, exponent = 18, 18
    full_period = 1 << (cut - 2)
    span = 60 * full_period
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
    ]
    suffix = ["--modulus", "5", "--max-observer-terms"]
    assert main([*flags, f"{exponent},{cut},1,{full_period + 1}", *suffix, "4096"]) == 3
    _assert_refusal(capsys.readouterr().out)

    assert main([*flags, f"{exponent},{cut},1,{span - 1}", *suffix, "1"]) == 0
    packet = _packet(capsys.readouterr().out)
    digit = pow(5, exponent + span - 1, 10**cut) // 10 ** (cut - 1)
    assert packet["matrix"] == [[0, 1], [1, (-(digit + 1)) % 5]]
    assert packet["work"] == {
        "rows": 1,
        "digits": 1,
        "digit_folds": 1,
        "matrix_joins": 0,
    }


def test_temporal_band_counts_digit_folds_and_matrix_products_separately(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            [
                *_BASE,
                *_CF,
                "--continued-fraction-temporal-band",
                "4,4,2,19",
                "--modulus",
                "25",
            ]
        )
        == 0
    )
    packet = _packet(capsys.readouterr().out)
    assert packet["work_schema_version"] == 3
    assert packet["work"] == {
        "rows": 4,
        "digits": 8,
        "digit_folds": 8,
        "matrix_joins": 4,
    }


@pytest.mark.parametrize("modulus", (5, 25))
@pytest.mark.parametrize(
    ("exponent", "rotor", "defect", "matched", "selected_width"),
    (
        (5, "1,7,3,1,3", -33, 1, 1),
        (4, "8,13,3,1,3", 28, 1, 1),
        (5, "125,1001,3,1,3", -219, 3, 1),
        (5, "1,7,3,2,3", -316, 0, 2),
    ),
)
def test_source_checked_rational_rotor_and_first_digit_exit(
    exponent: int,
    rotor: str,
    defect: int,
    matched: int,
    selected_width: int,
    modulus: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    span = int(rotor.rsplit(",", 1)[-1])
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        f"{exponent},4,4,{span}",
        "--modulus",
        str(modulus),
    ]
    assert main(flags) == 0
    reference = _packet(capsys.readouterr().out)
    assert main([*flags, "--continued-fraction-rotor", rotor]) == 0
    packet = _packet(capsys.readouterr().out)
    assert packet["matrix"] == reference["matrix"]
    for key in reference:
        if key != "work":
            assert packet[key] == reference[key]
    action = mapping(packet["rotor"])
    assert action["matched_rows"] == matched
    assert action["first_exit_exponent"] == (
        exponent + matched if matched < span else None
    )
    assert action["rotor_digits"] == matched * selected_width
    assert action["signed_defect"] == defect


def test_rational_rotor_refuses_wrong_drive_and_work_budget(
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_temporal_band as temporal

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("refused rotor opened physical source rows")

    monkeypatch.setattr(temporal, "fold_temporal_rows", forbidden)
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        "5,4,4,4",
        "--modulus",
        "5",
    ]
    assert main([*flags, "--continued-fraction-rotor", "2,13,3,1,4"]) == 3
    packet = _packet(capsys.readouterr().out)
    assert packet["status"] == "unavailable"
    assert packet["reason"] == "rotor drive does not match the physical source"
    assert (
        main(
            [
                *flags,
                "--continued-fraction-rotor",
                "1,7,3,1,4",
                "--max-observer-terms",
                "15",
            ]
        )
        == 3
    )
    _assert_refusal(capsys.readouterr().out)


def test_rotor_logarithmic_first_exit_at_last_row(
    capsys: pytest.CaptureFixture[str],
) -> None:
    phase = 5**126
    denominator = 8 * phase + 1
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        "5,4,4,128",
        "--modulus",
        "25",
    ]
    assert main(flags) == 0
    expected = _packet(capsys.readouterr().out)
    rotor = f"{phase},{denominator},3,1,128"
    assert main([*flags, "--continued-fraction-rotor", rotor]) == 0
    actual = _packet(capsys.readouterr().out)
    assert actual["matrix"] == expected["matrix"]
    response = mapping(actual["rotor"])
    assert response["matched_rows"] == 127
    assert response["first_exit_exponent"] == 132
    probes = response["threshold_probes"]
    assert type(probes) is int and probes <= 12


@pytest.mark.parametrize(
    "rotor",
    ("1,10,3,1,3", "1,7,3,1,2", "1,7,5,1,3", "1,7,3,1"),
)
def test_rotor_rejects_invalid_geometry_and_phase(
    rotor: str, capsys: pytest.CaptureFixture[str]
) -> None:
    flags = [
        *_BASE,
        *_CF,
        "--continued-fraction-temporal-band",
        "5,4,4,3",
        "--modulus",
        "25",
        "--continued-fraction-rotor",
        rotor,
    ]
    try:
        result = main(flags)
    except SystemExit as error:
        assert error.code == 2
    else:
        assert result == 2
    assert capsys.readouterr().err

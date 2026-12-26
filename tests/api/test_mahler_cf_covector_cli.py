"""Public CF polynomial controls through the family registry and serializer."""

import json

import pytest

from number_compiler.api.cli import main

_BASE = [
    "antihydra",
    "--nth",
    "0",
    "--no-value",
    "--format",
    "json",
    "--info",
    "arithmetic.continued-fraction",
]


def test_temporal_covector_packet(capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        *_BASE,
        "--continued-fraction-temporal-band",
        "2,2,2,100000001",
        "--continued-fraction-covector=-1,-6,2",
        "--modulus",
        "625",
        "--max-observer-terms",
        "0",
    ]
    assert main(args) == 0
    p = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert p["status"] == "available" and p["coefficients"] == [624, 619, 2]
    assert p["cycle_order"] == 1 and not p["work"]["digits"]
    assert "matrix" not in p


@pytest.mark.parametrize(
    ("limit", "decision", "roots"), [(1, "unresolved", 1), (2, "excluded", 0)]
)
def test_polynomial_packet(
    capsys: pytest.CaptureFixture[str], limit: int, decision: str, roots: int
) -> None:
    assert main(
        [
            *_BASE,
            "--continued-fraction-polynomial=-1,0,0,225",
            "--continued-fraction-max-coefficients",
            str(limit),
        ]
    ) == (3 if decision == "unresolved" else 0)
    p = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert p["status"] == ("unavailable" if decision == "unresolved" else "available")
    assert p["decision"] == decision and p["remaining_roots"] == roots
    assert p["first_prefix"] == (2 if limit == 2 else None)


def test_distinct_cf_scopes(capsys: pytest.CaptureFixture[str]) -> None:
    for extra in (
        ["--continued-fraction-covector=1,2"],
        ["--continued-fraction-polynomial=1,2", "--continued-fraction-band", "2,2,2,1"],
        ["--continued-fraction-temporal-band", "2,2,2,9", "--modulus", "25"],
    ):
        assert main([*_BASE, *extra]) != 0
        assert not capsys.readouterr().out


def test_complete_covector_has_no_padding_or_matrix(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = [
        *_BASE,
        "--continued-fraction-complete-rows",
        "2",
        "--continued-fraction-covector=0,-1,0,0,0,1,0",
        "--modulus",
        "5",
        "--max-observer-terms",
        "0",
    ]
    assert main(args) == 0
    p = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    # 5, 25 supply three actual digits, so the determinant has negative sign.
    assert p["coefficients"] == [0, 1, 0, 0, 0, 4, 0] and not p["work"]["digits"]
    assert p["authority_scope"] == "complete-row-covector"
    assert "matrix" not in p and "width" not in p
    for extra in (
        ["--continued-fraction-complete-rows", "2", "--modulus", "7"],
        [
            "--continued-fraction-complete-rows",
            "2",
            "--continued-fraction-covector=1,2",
            "--modulus",
            "5",
        ],
        [*args[len(_BASE) :], "--continued-fraction-temporal-band", "2,2,2,9"],
        [*args[len(_BASE) :], "--continued-fraction-polynomial=1,2"],
    ):
        assert main([*_BASE, *extra]) != 0
        assert not capsys.readouterr().out


@pytest.mark.parametrize("selection", ["defect", "exact-count"])
def test_projective_cli_separates_parity_and_count(
    selection: str, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )

    def forbidden(*args: object) -> None:
        raise AssertionError("projective query opened physical rows")

    monkeypatch.setattr(Pow5OrderedBlockSource, "row_digits", forbidden)
    flag = f"--continued-fraction-{selection}"
    for sector in range(6):
        assert main([*_BASE, flag, f"9,9,5,0,1,31,32,{sector}"]) == 0
        packet = json.loads(capsys.readouterr().out)["info"][
            "arithmetic.continued-fraction"
        ]
        expected = 0
        for u in range(32, 64):
            images: list[tuple[int, int]] = []
            for multiplier in (1, 5):
                word = ((1 + 4 * u) * multiplier % 512) * 5**9 // 10000
                x, y = (1, 0) if sector == 5 else (sector, 1)
                for digit in reversed(f"{word:05d}"):
                    x, y = ((int(digit) + 1) * x + y) % 5, x
                images.append((x, y))
            (a, b), (c, d) = images
            expected += (a * d - b * c) % 5 != 0
        assert packet["parity"] == expected % 2
        assert packet["work"]["coefficient_work"] > 0
        if selection == "exact-count":
            assert packet["count"] == expected
        else:
            assert "count" not in packet


def test_rule90_phase_face_uses_forward_coordinates_without_rows(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.automata import lucas_rank
    from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )
    from tests.sequences.antihydra.test_mahler_cf_lucas_carry import (
        literal_projective_mask,
    )

    face = MaskedFace(5)
    assert tuple(
        bit for bit in range(16) if lucas_rank.rule90_source_point(face, bit)
    ) == (0, 2, 8, 10)
    assert tuple(
        u for u in range(32) if lucas_rank.rule90_source_point(face, 2 * u)
    ) == (0, 1, 4, 5)
    expected = literal_projective_mask(8, 4, (0, 1), face)
    assert expected == 21

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("phase-only query materialized a source row")

    monkeypatch.setattr(lucas_rank, "rule90_source_window", forbidden)
    monkeypatch.setattr(Pow5OrderedBlockSource, "row_digits", forbidden)
    assert (
        main(
            [
                *_BASE,
                "--continued-fraction-defect",
                "8,8,4,0,1,5,0,0",
                "--max-observer-terms",
                "4096",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"][
        "arithmetic.continued-fraction"
    ]
    assert packet["authority_scope"] == "settled-projective-defect"
    assert (packet["exponent"], packet["free_mask"], packet["fixed_mask"]) == (8, 5, 0)
    assert packet["parity"] == expected & 1
    assert 0 < packet["work"]["coefficient_work"] <= 4096
    assert "matrix" not in packet and "digits" not in packet


@pytest.mark.parametrize(
    "coordinates",
    [
        "9,9,5,0,1,31,1,0",
        "9,9,5,1,0,31,32,0",
        "9,9,5,0,1,31,32,6",
        "8,9,5,0,1,31,32,0",
        "8,8,4,0,1,32,0,0",
    ],
)
def test_invalid_projective_inlet(
    coordinates: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main([*_BASE, "--continued-fraction-defect", coordinates]) == 2
    assert not capsys.readouterr().out

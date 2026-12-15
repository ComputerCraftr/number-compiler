"""Check exclusive source geometry and budget admission before the receiver."""

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.antihydra import mahler_cf_faces


@pytest.mark.parametrize(
    "modulus,geometry,extra",
    [
        ("5", "1000,12,5,12", []),
        ("65537", "1000,12,1,12", []),
        ("65537", "11,12,5,12", []),
        ("65537", "1000,12,12,12", []),
        ("65537", "1000,12,5,26", []),
        ("65537", "1000,12,5,12", ["--continued-fraction-complete-rows", "4"]),
        ("65537", "1000,12,5,12", ["--max-output-bits", "16"]),
    ],
)
def test_face_guard_precedes_acquisition(
    modulus: str, geometry: str, extra: list[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("unexpected source acquisition")

    monkeypatch.setattr(mahler_cf_faces, "pow5_faces", forbidden)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.continued-fraction",
                "--modulus",
                modulus,
                "--continued-fraction-face-sums",
                geometry,
                *extra,
            ]
        )
        == 2
    )

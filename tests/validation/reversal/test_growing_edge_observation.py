"""Exercise growing-edge admission through the public units-first CLI."""

import json

import pytest

from number_compiler.api import cli
from number_compiler.sequences.double_reverse import (
    diagonal_c0_aperture,
    packed_c0_aperture,
)

pytestmark = pytest.mark.validation


def _forbid(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("eligible band fell through to another source")


@pytest.mark.parametrize(("tick", "start", "count"), [(213, 0, 7), (225, 2, 5)])
def test_cli_uses_authenticated_edge(
    tick: int,
    start: int,
    count: int,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api import spatial_band_observation

    monkeypatch.setattr(spatial_band_observation, "observe", _forbid)
    monkeypatch.setattr(packed_c0_aperture, "issue_packed_c0_aperture", _forbid)
    monkeypatch.setattr(diagonal_c0_aperture, "issue_diagonal_inlet", _forbid)
    status = cli.main(
        [
            "2rev10",
            "--seed",
            "1",
            "--nth",
            str(tick),
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
            "--format",
            "json",
        ]
    )
    assert status == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["index"] == tick and packet["value"] is None
    band = packet["info"]["spatial.digit-band"]
    assert band["order"] == "units-first"
    assert band["digits"] == "2435394"[start : start + count]

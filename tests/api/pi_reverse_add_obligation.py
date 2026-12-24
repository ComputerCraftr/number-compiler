"""Explicit open proof obligation. Its expected failure cannot certify a unit run."""

import pytest

from number_compiler.api.cli import main


@pytest.mark.xfail(
    strict=True,
    raises=AssertionError,
    reason="reverse-add open-source phase is not yet certified; see docs/proved-to-production.md",
)
def test_pi_reverse_add_requires_certified_phase(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            ["reverse-add", "--seed", "120+pi", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    capsys.readouterr()

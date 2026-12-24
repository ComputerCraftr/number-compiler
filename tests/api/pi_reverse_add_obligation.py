"""Explicit open proof obligation. Its expected failure cannot certify a unit run."""

import pytest

from number_compiler.api.cli import main


@pytest.mark.parametrize(("seed", "tick"), (("root(3,2)", "1"), ("120+pi", "2")))
@pytest.mark.xfail(
    strict=True,
    raises=AssertionError,
    reason="reverse-add open-source phase is not yet certified; see docs/proved-to-production.md",
)
def test_irrational_reverse_add_requires_certified_phase(
    seed: str,
    tick: str,
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(
            ["reverse-add", "--seed", seed, "--nth", tick, "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    capsys.readouterr()

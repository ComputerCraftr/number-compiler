"""C0 fallback diagnostics belong to the current acquisition."""

import pytest

from number_compiler.api.cli import main
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedAperture,
    C0PointedDemand,
    C0PointedOwner,
)


def test_stale_refusal_counter_does_not_label_a_new_fallback(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    original = C0PointedOwner.__init__

    def initialize(
        self: C0PointedOwner,
        demand: C0PointedDemand,
        *,
        max_nodes: int | None,
        max_cache_entries: int | None,
    ) -> None:
        original(self, demand, max_nodes=max_nodes, max_cache_entries=max_cache_entries)
        self.ledger.bump(keys.DOUBLE_REVERSE_C0_SOURCE_GUARD_REFUSALS)

    def decline(
        self: C0PointedOwner,
        demand: C0PointedDemand,
        *,
        retain_source: bool = False,
        source_width: int | None = None,
    ) -> C0PointedAperture | None:
        del self, demand, retain_source, source_width
        return None

    monkeypatch.setattr(C0PointedOwner, "__init__", initialize)
    monkeypatch.setattr(C0PointedOwner, "acquire", decline)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                "9967",
                "--max-state-bits",
                "16384",
                "--no-value",
                "--info",
                "spatial.stencil",
                "--spatial-stencil-position",
                "414",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 2
    )
    error = capsys.readouterr().err
    assert "step budget" in error
    assert "source guard" not in error

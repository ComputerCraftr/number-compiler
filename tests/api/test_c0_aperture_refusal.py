"""C0 fallback diagnostics belong to the current acquisition."""

import pytest

from number_compiler.api.cli import main
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    C0PointedAperture,
    C0PointedDemand,
    C0PointedOwner,
)
from tests.support.assertions import assert_json_budget_refusal

# This bounded seed-1 query reaches the C0 acquisition before the step fallback.
_C0_APERTURE_TICK = 9_967
_C0_CUT_FROM_UNITS = 414  # The 415th digit in units-first order.
_APERTURE_STATE_BITS = 16_384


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

    def decline_packed(
        self: C0PointedOwner, demand: C0PointedDemand
    ) -> C0PointedAperture | None:
        del self, demand
        return None

    monkeypatch.setattr(C0PointedOwner, "__init__", initialize)
    monkeypatch.setattr(C0PointedOwner, "acquire_packed", decline_packed)
    monkeypatch.setattr(C0PointedOwner, "acquire", decline)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "1",
                "--nth",
                str(_C0_APERTURE_TICK),
                "--max-state-bits",
                str(_APERTURE_STATE_BITS),
                "--no-value",
                "--info",
                "spatial.stencil",
                "--spatial-stencil-position",
                str(_C0_CUT_FROM_UNITS),
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 2
    )
    error = assert_json_budget_refusal(capsys, "step budget")
    assert "source guard" not in error

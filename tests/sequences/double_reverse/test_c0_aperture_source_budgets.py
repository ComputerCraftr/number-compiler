"""Admission charges the physical aperture before executing its digit rail."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import c0_pointed_aperture as aperture


@pytest.mark.parametrize("generation", [9967, 11695])
def test_deep_source_aperture_respects_default_budget_before_work(
    generation: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("an unadmitted aperture attempted physical rail work")

    monkeypatch.setattr(aperture, "_portable", forbidden)
    monkeypatch.setattr(aperture, "_native_rail", forbidden)
    ledger = ResourceLedger()
    issued = aperture.c0_pointed_aperture(
        1,
        generation,
        414,
        max_steps=4096,
        max_state_bits=4096,
        ledger=ledger,
        retain_source=True,
    )
    assert issued is None
    assert ledger.counters["double_reverse_c0_source_budget_refusals"] == 1
    assert ledger.entries == ledger.nodes == 0

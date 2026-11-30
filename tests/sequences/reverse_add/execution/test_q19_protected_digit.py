"""Source-issued EQ cones at the actual pointed digit receiver."""

from __future__ import annotations

import pytest

from number_compiler.api.number_api import NumberCompiler, PoweredReverseAddTermPayload
from number_compiler.api.query_types import ReverseAddTermQuery
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_conditional_stencil import (
    GuardedPairStencil,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_uniform_cone import (
    CertifiedUniformCone,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("4" * 300 + "5" * 300, 9),
        ("9" + "4" * 299 + "5" * 299 + "9", 0),
    ],
)
def test_pointed_digit_uses_authenticated_eq_cone(
    text: str, expected: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = int(text)
    value = source
    for _ in range(16):
        value += int(str(value)[::-1])
    assert digits_lsd(value, 10)[150] == expected

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("protected point reopened temporal Q19 work")

    monkeypatch.setattr(ReversePairQ19OutputOwner, "apply_pair_step", forbidden)
    monkeypatch.setattr(
        ReversePairQ19OutputOwner, "apply_punctured_pair_block", forbidden
    )
    monkeypatch.setattr(ReversePairQ19OutputOwner, "certify_border_growth", forbidden)
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, source, 16, base=10)
    try:
        assert workspace.digit(150) == expected
        assert workspace.audit_snapshot().image is None
        assert ledger.counters["reverse_q19_authorized_bulk_temporal_cells"] == 1
    finally:
        workspace.dispose()
        assert ledger.entries == ledger.nodes == 0

    compiler = NumberCompiler()
    query = ReverseAddTermQuery(16, seed=source, base=10)
    try:
        assert compiler.project_digit(query, 150) == expected
    finally:
        projected = compiler.project(query)
        assert isinstance(projected.payload, PoweredReverseAddTermPayload)
        published = projected.payload.term.published_workspace
        if published is not None:
            published.dispose()


@pytest.mark.parametrize("perturbation", [10**149, 4 * 10**299 + 5 * 10**300])
def test_pointed_digit_falls_back_without_an_eq_cone(perturbation: int) -> None:
    source = int("4" * 300 + "5" * 300) + perturbation
    value = source
    for _ in range(4):
        value += int(str(value)[::-1])
    expected = digits_lsd(value, 10)[150]
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, source, 4, base=10)
    try:
        assert workspace.digit(150) == expected
        assert ledger.counters.get("reverse_q19_authorized_bulk_temporal_cells", 0) == 0
        if perturbation > 10**200:
            owner = workspace.adapter.audit_snapshot().q19_owner
            assert owner is not None
            stencil = GuardedPairStencil.from_occurrence(owner, owner.initial)
            assert (stencil.carry_at(owner, 150), stencil.carry_at(owner, 449)) == (
                0,
                1,
            )
    finally:
        workspace.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_pointed_digit_rejects_a_valid_foreign_cone(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = int("4" * 300 + "5" * 300)
    foreign_ledger = ResourceLedger()
    foreign = ReversePairQ19OutputOwner(foreign_ledger, digits_lsd(source, 10), base=10)
    cone = foreign.authorize_temporal_cell(foreign.initial, steps=16, coordinate=150)
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, source, 16, base=10)
    try:

        def foreign_cone(*_args: object, **_kwargs: object) -> CertifiedUniformCone:
            return cone

        monkeypatch.setattr(
            ReversePairQ19OutputOwner,
            "authorize_temporal_cell",
            foreign_cone,
        )
        with pytest.raises(ValueError, match="does not match its receiver"):
            workspace.digit(150)
    finally:
        workspace.dispose()
        foreign.dispose()
        assert ledger.entries == ledger.nodes == 0
        assert foreign_ledger.entries == foreign_ledger.nodes == 0

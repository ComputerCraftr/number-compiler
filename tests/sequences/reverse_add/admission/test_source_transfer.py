"""Finite reverse/add transfer stays attached to completed source children."""

from typing import cast

import pytest

from number_compiler.sequences.reverse_add.admission.source_transfer import (
    PAIR_COORDINATE_ORDER,
    source_transfer_packet,
)
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm
from tests.sequences.source_transfer_support import assert_exact_source_transfer_path


def _reverse_add(value: int) -> int:
    return value + int(str(value)[::-1])


def _pair(value: int, depth: int) -> tuple[int, int]:
    digits = str(value)
    # Q19 matrix coordinates follow the established lower/LSD-inward first
    # ordering used by the source-border rows.
    return int(digits[-1 - depth]), int(digits[depth])


def test_reverse_add_transfer_joins_forward_children_from_query_endpoint() -> None:
    generation = 79
    source = 196
    for _ in range(generation):
        source = _reverse_add(source)
    expected = [source]
    for _ in range(2):
        expected.append(_reverse_add(expected[-1]))

    term = ReverseAddPoweredTerm(196, generation)
    packet = source_transfer_packet(term, steps=2, pair_depth=1, trace=True)
    trace = packet["trace"]
    assert isinstance(trace, dict)
    trace_packet = cast(dict[str, object], trace)
    detailed_packet = dict(packet)
    detailed_packet.update(trace_packet)

    assert_exact_source_transfer_path(
        detailed_packet,
        tuple(_pair(value, 1) for value in expected),
        physical_interval=(generation, generation + 2),
        border_span=1,
        pair_coordinate_order=PAIR_COORDINATE_ORDER,
    )


def test_reverse_add_transfer_reuses_a_warm_query_endpoint(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    generation = 79
    term = ReverseAddPoweredTerm(196, generation)
    workspace = term.source_workspace()
    owner, endpoint, _reused, _applications = workspace.completed_q19_occurrence()

    def forbid_cold_source_image(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("warm reverse/add endpoint requested a cold image")

    monkeypatch.setattr(
        type(workspace.scheduler), "source_image_demanded", forbid_cold_source_image
    )
    packet = source_transfer_packet(term, steps=1, pair_depth=1)

    assert packet["status"] == "available"
    assert packet["source_root_local_diagnostic"] == endpoint.root
    assert packet["source_generation"] == endpoint.temporal_steps
    assert packet["future_q19_roots_constructed"] is False
    assert packet["matrix_semantics"] == "projected_source_word_overapproximation"
    assert owner is workspace.adapter.audit_snapshot().q19_owner


def test_reverse_add_generation_257_uses_reflected_incoming_carry() -> None:
    term = ReverseAddPoweredTerm(196, 257)
    packet = source_transfer_packet(term, steps=1, pair_depth=1, trace=True)

    assert packet["status"] == "available"
    trace = packet["trace"]
    assert isinstance(trace, dict)
    assert trace["source_pair_path"] == ((2, 3), (5, 6))


def test_reverse_add_summary_does_not_build_future_q19_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    term = ReverseAddPoweredTerm(196, 79)
    workspace = term.source_workspace()
    workspace.completed_q19_occurrence()

    def forbid_future_child(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("summary matrix constructed a future Q19 child")

    monkeypatch.setattr(
        type(workspace.adapter.audit_snapshot().q19_owner),
        "apply_pair_step",
        forbid_future_child,
    )
    packet = source_transfer_packet(term, steps=2, pair_depth=1)

    assert packet["status"] == "available"
    assert packet["future_q19_roots_constructed"] is False
    assert packet["source_root_assignment_joined"] is False
    assert "trace" not in packet


def test_source_transfer_uses_issued_nonperiodic_ordered_pair(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.admission.q19_border_control import (
        CertifiedBorderGrowth,
    )
    from number_compiler.sequences.reverse_add.carry_boundary import (
        guarded_nonperiodic_window as firewall,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )

    generation, depth = 40, 3
    value = 196
    for _ in range(generation + 1):
        value = _reverse_add(value)
    term = ReverseAddPoweredTerm(196, generation)
    workspace = term.source_workspace()
    owner, endpoint, _reused, _applications = workspace.completed_q19_occurrence()
    calls: list[tuple[tuple[int, int], int]] = []
    original = firewall.certified_nonperiodic_ordered_window

    def tracked(
        self: ReversePairQ19OutputOwner,
        certificate: CertifiedBorderGrowth,
        *,
        start: int,
        count: int,
        halo: int,
        max_cells: int,
        max_work: int,
    ) -> tuple[tuple[int, int], ...]:
        before = self.ledger.counters.get("reverse_q19_point_region_visits", 0)
        result = original(
            self,
            certificate,
            start=start,
            count=count,
            halo=halo,
            max_cells=max_cells,
            max_work=max_work,
        )
        calls.append(
            (
                result[0],
                self.ledger.counters.get("reverse_q19_point_region_visits", 0) - before,
            )
        )
        return result

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("source transfer acquired a future Q19 root")

    try:
        monkeypatch.setattr(firewall, "certified_nonperiodic_ordered_window", tracked)
        monkeypatch.setattr(owner, "apply_pair_step", forbidden)
        packet = source_transfer_packet(term, steps=1, pair_depth=depth)
        assert packet["status"] == "available"
        assert packet["source_root_local_diagnostic"] == endpoint.root
        assert packet["conditional_endpoint_pairs"] == (_pair(value, depth),)
        target = _pair(value, depth)
        assert calls and calls[0][0] == target and calls[0][1] > 0
        assert target[0] != target[1]
        from number_compiler.sequences.reverse_add.carry_boundary.temporal_depth_transfer_matrix import (
            BooleanPairMatrix,
        )

        # Both coordinates have the same sum. Only the issued orientation survives.
        alternatives = (target, (target[1], target[0]))

        def ambiguous(
            _matrix: BooleanPairMatrix, _source: tuple[int, int]
        ) -> tuple[tuple[int, int], ...]:
            return alternatives

        monkeypatch.setattr(BooleanPairMatrix, "endpoints", ambiguous)
        refined = source_transfer_packet(term, steps=1, pair_depth=depth)
        assert refined["conditional_endpoint_pairs"] == (target,)
        assert packet["future_q19_roots_constructed"] is False
        assert packet["source_pair_path_guarded"] is False
    finally:
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0


@pytest.mark.parametrize("unfunded", (False, True))
def test_source_transfer_keeps_relation_when_pair_sum_declines(
    unfunded: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.sequences.reverse_add.carry_boundary import (
        guarded_nonperiodic_window as firewall,
    )
    from number_compiler.sequences.reverse_add.carry_boundary.guarded_nonperiodic_window import (
        UnresolvedPairWindow,
    )

    term = ReverseAddPoweredTerm(196, 40)
    workspace = term.source_workspace()
    try:

        def decline(*_args: object, **_kwargs: object) -> None:
            if unfunded:
                raise BlockContextBudgetExceeded("bounded projection refused")
            raise UnresolvedPairWindow("unknown carry inlet")

        monkeypatch.setattr(firewall, "certified_nonperiodic_ordered_window", decline)
        packet = source_transfer_packet(term, steps=1, pair_depth=3)
        assert packet["status"] == "available"
        assert packet["conditional_endpoint_pairs"] == ((5, 4), (5, 5))
        assert packet["future_q19_roots_constructed"] is False
    finally:
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0

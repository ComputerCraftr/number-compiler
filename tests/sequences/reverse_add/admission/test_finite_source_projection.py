"""Physical source-bound two-layer apertures in a real digit consumer."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.scoped_handles import ExactSource
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.finite_source_projection import (
    issued_prefix_carry,
    issued_third_digit,
)
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.execution.recursive_cutover import (
    ReverseRecursiveTemporalCutover,
)


def _step(digits: tuple[int, ...], base: int) -> tuple[int, ...]:
    carry = 0
    out: list[int] = []
    for a, b in zip(digits, reversed(digits), strict=True):
        carry, digit = divmod(a + b + carry, base)
        out.append(digit)
    if carry:
        out.append(carry)
    return tuple(out)


@pytest.mark.parametrize(
    ("base", "digits"),
    (
        (
            2,
            (
                0,
                0,
                1,
                0,
                0,
                1,
                0,
                1,
                1,
                1,
                1,
                1,
                1,
                0,
                1,
                0,
                1,
                0,
                1,
                0,
                1,
                1,
                0,
                0,
                0,
                0,
                1,
                1,
                1,
                1,
                0,
                1,
                0,
                0,
                1,
                0,
                0,
                0,
                0,
                1,
            ),
        ),
        (
            3,
            (
                2,
                1,
                1,
                2,
                1,
                1,
                2,
                2,
                2,
                1,
                1,
                2,
                2,
                2,
                1,
                0,
                1,
                0,
                1,
                1,
                2,
                1,
                2,
                1,
                1,
                1,
                1,
                0,
                2,
                2,
                1,
                2,
                2,
                0,
                1,
                0,
                0,
                0,
                0,
                2,
            ),
        ),
        (
            4,
            (
                1,
                1,
                2,
                0,
                3,
                0,
                1,
                3,
                2,
                0,
                3,
                1,
                2,
                3,
                2,
                1,
                1,
                3,
                2,
                1,
                1,
                3,
                3,
                0,
                2,
                2,
                1,
                3,
                3,
                0,
                0,
                3,
                0,
                2,
                2,
                0,
                1,
                1,
                2,
                1,
            ),
        ),
    ),
)
def test_issued_two_births_feed_real_third_digit(
    base: int, digits: tuple[int, ...], monkeypatch: pytest.MonkeyPatch
) -> None:
    seed = sum(d * base**i for i, d in enumerate(digits))
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, seed, 3, base=base)
    scratch_owner = None
    try:
        workspace.width()
        source = workspace.actions.source(workspace.source)
        ports = workspace.adapter.ports(source)
        scratch_owner = ports.audit_snapshot().workspace_owner
        ports.second_width()
        first = _step(digits, base)
        second = _step(first, base)
        assert issued_prefix_carry(ports, 1, len(digits)) == len(first) - len(digits)
        assert issued_prefix_carry(ports, 2, len(first)) == len(second) - len(first)
        expected = digits
        for _ in range(3):
            expected = _step(expected, base)
        assert expected[8] != 0

        def forbidden(*_args: object, **_kwargs: object) -> int:
            raise AssertionError("issued finite digit entered recursive observation")

        monkeypatch.setattr(ReverseRecursiveTemporalCutover, "digit", forbidden)
        assert workspace.digit(8) == expected[8]
        assert ledger.counters["reverse_source_finite_third_digit_demands"] == 1
        assert (
            ledger.counters["reverse_source_finite_third_digit_work"]
            == 21 * 8 * (2 * base - 1) ** 2
        )
        with pytest.raises(ValueError, match="foreign"):
            issued_third_digit(
                ports, ExactSource(source.digits, base, orbit="reverse-add"), 8
            )
    finally:
        workspace.dispose()
        if scratch_owner is not None:
            assert ledger.account_usage(scratch_owner) == (0, 0)


def test_missing_birth_and_unfunded_scratch_fall_back(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    base = 3
    digits = (
        2,
        1,
        1,
        2,
        1,
        1,
        2,
        2,
        2,
        1,
        1,
        2,
        2,
        2,
        1,
        0,
        1,
        0,
        1,
        1,
        2,
        1,
        2,
        1,
        1,
        1,
        1,
        0,
        2,
        2,
        1,
        2,
        2,
        0,
        1,
        0,
        0,
        0,
        0,
        2,
    )
    seed = sum(d * base**i for i, d in enumerate(digits))
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, seed, 3, base=base)
    scratch_owner = None
    try:
        workspace.width()
        source = workspace.actions.source(workspace.source)
        ports = workspace.adapter.ports(source)
        scratch_owner = ports.audit_snapshot().workspace_owner
        assert issued_third_digit(ports, source, 8) is None
        ports.second_width()
        before = ledger.entries, ledger.nodes
        before_reads = ledger.counters.get("reverse_source_pullback_pair_reads", 0)
        reserve = ledger.reserve

        def reject(owner: int, *, entries: int = 0, nodes: int = 0) -> None:
            if (entries, nodes) == (72, 72):
                raise BlockContextBudgetExceeded("aperture not funded")
            reserve(owner, entries=entries, nodes=nodes)

        monkeypatch.setattr(ledger, "reserve", reject)
        assert issued_third_digit(ports, source, 8) is None
        assert (ledger.entries, ledger.nodes) == before
        assert (
            ledger.counters.get("reverse_source_pullback_pair_reads", 0) == before_reads
        )
        assert ledger.counters.get("reverse_source_finite_third_digit_work", 0) == 0
        assert workspace.digit(8) == _step(_step(_step(digits, base), base), base)[8]
        assert ledger.counters.get("reverse_source_finite_third_digit_demands", 0) == 0
    finally:
        workspace.dispose()
        if scratch_owner is not None:
            assert ledger.account_usage(scratch_owner) == (0, 0)


@pytest.mark.parametrize("seed", (190, 191))
def test_short_source_cannot_supply_aperture(seed: int) -> None:
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, seed, 3, base=10)
    try:
        source = workspace.actions.source(workspace.source)
        ports = workspace.adapter.ports(source)
        before = ledger.counters.get("reverse_source_pullback_pair_reads", 0)
        assert issued_third_digit(ports, source, 8) is None
        assert ledger.counters.get("reverse_source_pullback_pair_reads", 0) == before
    finally:
        workspace.dispose()


def test_issued_neutral_halo_falls_back_without_claiming_digit() -> None:
    base = 2
    seed = 2**40 - 2**20
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, seed, 3, base=base)
    try:
        workspace.width()
        source = workspace.actions.source(workspace.source)
        ports = workspace.adapter.ports(source)
        ports.second_width()
        assert issued_third_digit(ports, source, 8) is None
        assert ledger.counters["reverse_source_finite_third_digit_work"] > 0
        before = ledger.counters.get("reverse_source_finite_third_digit_demands", 0)
        digits = source.digits
        for _ in range(3):
            digits = _step(digits, base)
        assert workspace.digit(8) == digits[8]
        assert (
            ledger.counters.get("reverse_source_finite_third_digit_demands", 0)
            == before
        )
    finally:
        workspace.dispose()

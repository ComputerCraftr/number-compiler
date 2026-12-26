"""Source-authenticated homogeneous temporal cone and fail-closed macro guards."""

from __future__ import annotations

from dataclasses import replace
from random import Random

import pytest

from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.hashlife.interfaces.border_macros import (
    BorderTemporalSpan,
    require_exact_temporal_port_join,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys.reverse_add import (
    REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_uniform_cone import (
    CertifiedUniformCone,
    UniformConeNotAuthorized,
    authorize_uniform_cone,
    bulk_at,
    same_symbol_range,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def _rev(x: int) -> int:
    return int(str(x)[::-1])


def _pair_at(value: int, index: int) -> int:
    digits = str(value)[::-1]
    return int(digits[index]) + int(digits[-index - 1])


def _word_from_pairs(half: list[int], rng: Random) -> int:
    low: list[int] = []
    high: list[int] = []
    for index, s in enumerate(half):
        lo = max(0, s - 9)
        hi = min(9, s)
        if index == 0:
            hi = min(hi, s - 1)
            if hi < lo:
                raise ValueError("outer pair cannot be canonical")
        a = rng.randint(lo, hi)
        low.append(a)
        high.append(s - a)
    return int("".join(map(str, high)) + "".join(map(str, reversed(low))))


def test_uniform_bulk_temporal_square_without_any_completed_child(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    start = int("1" * 600)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    try:
        source = owner.initial

        def poisoned(*_args: object, **_kwargs: object) -> None:
            raise AssertionError("a source-closed interior power replayed Q19")

        monkeypatch.setattr(owner, "apply_pair_step", poisoned)
        monkeypatch.setattr(owner, "apply_punctured_pair_block", poisoned)
        action = owner.authorize_temporal_cell(source, steps=32, coordinate=300)
        action = action.square(owner).square(owner)
        assert action.steps == 128
        assert action.source == source
        x = start
        for t in range(129):
            assert action.at(t) == _pair_at(x, 300), t
            x += _rev(x)
        assert action.five_band in ("lt_low", "lt_high", "eq", "gt_low", "gt_high")
        assert action.f5 == action.coefficient % 5
        assert ledger.counters.get("reverse_q19_primitive_pair_applications", 0) == 0
        assert ledger.counters.get("reverse_q19_punctured_t4_applications", 0) == 0
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_all_reset_pairs_and_uniform_eq_first_reset() -> None:
    for d in range(1, 10):
        start = int(str(d) * 500)
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
        try:
            power = owner.authorize_temporal_cell(
                owner.initial, steps=80, coordinate=250
            )
            x = start
            for t in range(81):
                assert power.at(t) == _pair_at(x, 250), (d, t)
                x += _rev(x)
        finally:
            owner.dispose()
            assert ledger.entries == ledger.nodes == 0

    start = int("4" * 250 + "5" * 250)  # all pair coefficients are 9
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    try:
        power = owner.authorize_temporal_cell(owner.initial, steps=80, coordinate=250)
        assert power.source_symbol == 9 and power.source_ingress == 0
        assert power.at(1) == 18
        x = start
        for t in range(81):
            assert power.at(t) == _pair_at(x, 250)
            x += _rev(x)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_random_protected_interior_and_all_growth_choices() -> None:
    rng = Random(1962026)
    checked = 0
    for _ in range(110):
        # An actual, completely arbitrary outer digit border surrounds a
        # homogeneous central core; growth is never supplied as an oracle.
        s = rng.randrange(19)
        half = [rng.randrange(1, 19)]
        half.extend(rng.randrange(19) for _ in range(48))
        half.extend([s] * 160)
        half.extend(rng.randrange(19) for _ in range(60))
        start = _word_from_pairs(half, rng)
        source_width = len(str(start))
        coord = 110
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
        try:
            try:
                power = owner.authorize_temporal_cell(
                    owner.initial, steps=20, coordinate=coord
                )
            except UniformConeNotAuthorized:
                # A nine-wire with asymmetric *actual* ingress is not closed.
                assert s == 9
                continue
            x = start
            for t in range(21):
                assert coord < len(str(x))
                assert power.at(t) == _pair_at(x, coord), (s, t, source_width)
                x += _rev(x)
            checked += 1
        finally:
            owner.dispose()
            assert ledger.entries == ledger.nodes == 0
    assert checked >= 95


def test_future_nongrowth_borrow_gate_matches_independent_digit_subtraction() -> None:
    for d in range(1, 10):
        start = int(str(d) * 300)
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
        try:
            action = owner.authorize_temporal_cell(
                owner.initial, steps=4, coordinate=150
            )
            x = start
            for t in range(4):
                y = x + _rev(x)
                z = y + _rev(y)
                if len(str(y)) == len(str(z)):
                    left = int(str(z)[150])
                    right = int(str(y)[150])
                    literal = tuple(int(left < right + b) for b in (0, 1))
                    assert action.next_quiet_borrow_response(t) == literal
                    carry = int(action.at(t + 1) > 9)
                    assert action.next_quiet_joint_xor_response(t) == tuple(
                        carry ^ b for b in literal
                    )
                x = y
        finally:
            owner.dispose()
            assert ledger.entries == ledger.nodes == 0


def test_guards_refuse_edge_overlap_and_mixed_core() -> None:
    start = int("1" * 401)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    other_ledger = ResourceLedger()
    foreign = ReversePairQ19OutputOwner(other_ledger, digits_lsd(start, 10), base=10)
    try:
        with pytest.raises(UniformConeNotAuthorized, match="halo"):
            authorize_uniform_cone(owner, owner.initial, steps=10, coordinate=5)
        with pytest.raises(UniformConeNotAuthorized, match="halo"):
            authorize_uniform_cone(owner, owner.initial, steps=150, coordinate=200)
        with pytest.raises(ValueError):
            authorize_uniform_cone(foreign, owner.initial, steps=2, coordinate=200)
    finally:
        owner.dispose()
        foreign.dispose()
        assert ledger.entries == ledger.nodes == 0
        assert other_ledger.entries == other_ledger.nodes == 0

    start = int("1" * 100 + "2" * 100 + "1" * 100)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    try:
        with pytest.raises(UniformConeNotAuthorized, match="not uniform"):
            owner.authorize_temporal_cell(owner.initial, steps=24, coordinate=90)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_virtual_repeat_is_checked_once_and_never_claimed_reachable() -> None:
    # This only tests the spatial SLP guard on a symbolic repetition. It
    # deliberately never fabricates an issued temporal source occurrence.
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(196, 10), base=10)
    try:
        long_word = owner.arena.repeat(owner.arena.terminal(6), 10**18)
        assert same_symbol_range(owner, long_word, 1, 10**18 - 1, 6)
        assert not same_symbol_range(owner, long_word, 1, 10**18 - 1, 8)
        assert bulk_at(6, 0, 10**18) == bulk_at(6, 0, 4 + (10**18 - 4) % 6)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_asymmetric_eq_wire_and_unprotected_square_fail_closed() -> None:
    start = _word_from_pairs([2] + [9] * 150 + [18], Random(13))
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    try:
        with pytest.raises(UniformConeNotAuthorized, match="asymmetric EQ"):
            owner.authorize_temporal_cell(owner.initial, steps=20, coordinate=80)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_uniform_cell_records_are_live_owner_checked_observations(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary import q19_uniform_cone

    start = int("1" * 400)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    cert = owner.authorize_temporal_cell(owner.initial, steps=12, coordinate=200)
    assert cert.coefficient == _pair_at(start, 200)

    def no_rederivation(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("issued uniform observation re-derived its full halo")

    monkeypatch.setattr(q19_uniform_cone, "_derive_uniform_cone", no_rederivation)
    assert cert.coefficient == _pair_at(start, 200)
    with pytest.raises(ValueError, match="issued by a Q19 owner"):
        replace(cert, source_symbol=cert.source_symbol + 1)
    with pytest.raises(ValueError, match="issued by a Q19 owner"):
        CertifiedUniformCone(
            cert.source, owner, cert.coordinate, cert.steps, 0, 0, cert.halo
        )
    owner.dispose()
    assert ledger.entries == ledger.nodes == 0
    with pytest.raises(ValueError, match="disposed"):
        _ = cert.coefficient
    with pytest.raises(ValueError, match="disposed"):
        cert.extend(owner, 1)


def test_uniform_square_refuses_insufficient_remaining_halo() -> None:
    start = int("1" * 250)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    try:
        action = owner.authorize_temporal_cell(owner.initial, steps=50, coordinate=125)
        with pytest.raises(UniformConeNotAuthorized, match="halo"):
            action.square(owner)
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_uniform_extension_rejects_altered_and_foreign_receipts_before_reissue(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.carry_boundary import q19_uniform_cone

    start = int("1" * 200)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
    foreign = ReversePairQ19OutputOwner(
        ResourceLedger(), digits_lsd(start, 10), base=10
    )
    try:
        action = owner.authorize_temporal_cell(owner.initial, steps=8, coordinate=100)

        def no_reissue(*_args: object, **_kwargs: object) -> None:
            pytest.fail("invalid receipt entered source halo admission")

        monkeypatch.setattr(q19_uniform_cone, "_derive_uniform_cone", no_reissue)
        with pytest.raises(ValueError, match="original owner"):
            action.extend(foreign, 1)
        object.__setattr__(action, "source_ingress", 1 - action.source_ingress)
        with pytest.raises(ValueError, match="altered"):
            action.extend(owner, 1)
    finally:
        owner.dispose()
        foreign.dispose()


@pytest.fixture
def ordered_joins(
    monkeypatch: pytest.MonkeyPatch,
) -> list[tuple[BorderTemporalSpan, BorderTemporalSpan]]:
    from number_compiler.sequences.reverse_add.carry_boundary import q19_uniform_cone

    joins: list[tuple[BorderTemporalSpan, BorderTemporalSpan]] = []

    def join(first: BorderTemporalSpan, second: BorderTemporalSpan) -> None:
        joins.append((first, second))
        require_exact_temporal_port_join(first, second)

    monkeypatch.setattr(q19_uniform_cone, "require_exact_temporal_port_join", join)
    return joins


def test_full_demand_repeat_checks_ordered_ports_once_and_source_halo(
    ordered_joins: list[tuple[BorderTemporalSpan, BorderTemporalSpan]],
) -> None:
    changed = list("1" * 200)
    changed[72] = "2"
    for text in ("1" * 200, "".join(changed)):
        start = int(text)
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits_lsd(start, 10), base=10)
        try:
            ordered_joins.clear()
            cone = owner.authorize_temporal_cell(
                owner.initial, steps=12, coordinate=100
            )
            result = cone.repeated_readout(6, 2)
            physical = start
            for _ in range(12):
                physical += _rev(physical)
            assert result == _pair_at(physical, 100) == 2
            assert len(ordered_joins) == 1
            first, second = ordered_joins[0]
            assert (first.offset, second.offset) == (0, 6)
            assert first.source_residue == first.endpoint_residue == 2
            assert second.source_residue == first.endpoint_residue
            assert second.endpoint_residue == 2
            assert ledger.counters[REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS] == 1
            if text != "1" * 200:
                with pytest.raises(UniformConeNotAuthorized, match="not uniform"):
                    owner.authorize_temporal_cell(
                        owner.initial, steps=24, coordinate=100
                    )
                assert ledger.counters[REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS] == 1
            with pytest.raises(UniformConeNotAuthorized, match="certified halo"):
                cone.repeated_readout(6, 3)
            with pytest.raises(UniformConeNotAuthorized, match="do not return"):
                cone.repeated_readout(5, 2)
            object.__setattr__(cone, "source_ingress", 1 - cone.source_ingress)
            with pytest.raises(ValueError, match="altered"):
                cone.repeated_readout(6, 2)
        finally:
            owner.dispose()
            assert ledger.entries == ledger.nodes == 0


def test_full_demand_repeat_retains_both_reset_one_ports(
    ordered_joins: list[tuple[BorderTemporalSpan, BorderTemporalSpan]],
) -> None:
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(int("9" * 200), 10), base=10)
    try:
        cone = owner.authorize_temporal_cell(owner.initial, steps=12, coordinate=100)
        assert cone.repeated_readout(6, 2) == 18
        assert len(ordered_joins) == 1
        first, second = ordered_joins[0]
        assert first.source_residue == first.endpoint_residue == 75
        assert second.source_residue == second.endpoint_residue == 75
    finally:
        owner.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_uniform_cone_cli_repeat_uses_actual_full_demand(
    capsys: pytest.CaptureFixture[str],
) -> None:
    import json

    from number_compiler.sequences.reverse_add.carry_boundary.q19_uniform_cone import (
        main,
    )

    changed = list("1" * 200)
    changed[72] = "2"
    args = [
        "--source-digits",
        "".join(changed),
        "--coordinate",
        "100",
        "--repeat-period",
        "6",
    ]
    assert main([*args, "--steps", "12"]) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["repeated_port"] == {
        "period": 6,
        "copies": 2,
        "coefficient": 2,
        "scope": "source-certified-interior-only",
    }
    assert packet["physical_q19_kernel_calls"] == 0
    import subprocess
    import sys

    refused = subprocess.run(
        [sys.executable, "-m", main.__module__, *args, "--steps", "24"],
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(refused.stdout)
    assert packet["status"] == "refused" and "not uniform" in packet["reason"]


@pytest.mark.parametrize("digit", (1, 3, 5, 9))
def test_pointed_digit_consumes_one_full_source_repeat(
    monkeypatch: pytest.MonkeyPatch, digit: int
) -> None:
    from number_compiler.sequences.reverse_add.admission.source_workspace import (
        ReverseSourceImageWorkspace,
    )

    start = int(str(digit) * 200)
    expected = start
    for _ in range(12):
        expected += _rev(expected)
    calls: list[tuple[int, int]] = []
    original = CertifiedUniformCone.repeated_readout

    def read(cone: CertifiedUniformCone, period: int, copies: int) -> int:
        calls.append((period, copies))
        return original(cone, period, copies)

    monkeypatch.setattr(CertifiedUniformCone, "repeated_readout", read)
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, start, 12, base=10)
    try:
        assert workspace.digit(80) == digits_lsd(expected, 10)[80]
        assert calls == [(6, 2)]
        assert ledger.counters[REVERSE_Q19_AUTHORIZED_BULK_TEMPORAL_CELLS] == 1
        assert ledger.counters.get("reverse_q19_primitive_pair_applications", 0) == 0
        assert ledger.counters.get("reverse_q19_punctured_t4_applications", 0) == 0
    finally:
        workspace.dispose()
        assert ledger.entries == ledger.nodes == 0


@pytest.mark.parametrize("case", ("phase", "source", "halo", "width"))
def test_pointed_repeat_refuses_unissued_cases_and_uses_exact_fallback(
    monkeypatch: pytest.MonkeyPatch, case: str
) -> None:
    from number_compiler.sequences.reverse_add.admission.source_workspace import (
        ReverseSourceImageWorkspace,
    )

    text = list("1" * 200)
    if case == "source":
        text[146] = "2"
    start = int("".join(text))
    steps = 13 if case == "phase" else 12
    coordinate = 38 if case == "halo" else 100 if case == "width" else 80
    expected = start
    for _ in range(steps):
        expected += _rev(expected)

    def forbidden(*_args: object, **_kwargs: object) -> int:
        pytest.fail("unissued source reached returning-port readout")

    monkeypatch.setattr(CertifiedUniformCone, "repeated_readout", forbidden)
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, start, steps, base=10)
    try:
        assert workspace.digit(coordinate) == digits_lsd(expected, 10)[coordinate]
    finally:
        workspace.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_pointed_repeat_rejects_a_forged_return_before_publication(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.reverse_add.admission.source_workspace import (
        ReverseSourceImageWorkspace,
    )

    def forged(_cone: CertifiedUniformCone, _period: int, _copies: int) -> int:
        return 3

    monkeypatch.setattr(CertifiedUniformCone, "repeated_readout", forged)
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(ledger, int("1" * 200), 12, base=10)
    try:
        with pytest.raises(ValueError, match="does not match its receiver"):
            workspace.digit(80)
    finally:
        workspace.dispose()
        assert ledger.entries == ledger.nodes == 0


def test_exhaustive_uniform_moore_closure() -> None:
    from number_compiler.sequences.reverse_add.carry_boundary.q19_uniform_cone import (
        uniform_cone_moore_certificate,
    )

    proof = uniform_cone_moore_certificate()
    assert proof.admitted_entry_states == 20
    assert proof.distinct_future_states == 10
    assert proof.future_coefficients == tuple(range(0, 19, 2))
    assert set(proof.cycle_lengths) == {1, 2, 6}
    for initial in range(19):
        for c in range(2) if initial == 9 else (int(initial > 9),):
            target = bulk_at(initial, c, 1)
            assert target in proof.future_coefficients
            assert bulk_at(initial, c, 200) == (bulk_at(target, int(target > 9), 199))

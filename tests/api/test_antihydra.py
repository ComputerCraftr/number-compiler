"""Independent literal, algebra, source-authority and CLI Antihydra controls."""

from __future__ import annotations

import json
from fractions import Fraction
from random import Random

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.antihydra.blocks import kernel, terminal_effect
from number_compiler.sequences.antihydra.certificate import check_implication, verify
from number_compiler.sequences.antihydra.machine import MACHINE_SHA256, LiteralMachine
from number_compiler.sequences.antihydra.mahler import tangent
from number_compiler.sequences.antihydra.observers import (
    SpaceTimeProjection,
    tape_projection,
)
from number_compiler.sequences.antihydra.runtime import CylinderEngine, Run, run
from number_compiler.sequences.antihydra.support import (
    directional_hasse,
    integer_binomial,
    move,
    section_suffix,
    sweep,
    tape_hasse,
    tape_intervals,
)
from tests.support.assertions import assert_json_budget_refusal


def test_cli_physical_receipt_requires_no_arithmetic_term(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("receipt verification constructed an arithmetic term")

    monkeypatch.setattr(
        "number_compiler.api.cli_context.QueryContext.raw_projected_term", forbidden
    )
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "3",
                "--no-value",
                "--info",
                "safety.certificate",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] is None
    assert packet["info"]["safety.certificate"]["certificate"]["ticks"] == 419


@pytest.mark.parametrize("a", range(4))
@pytest.mark.parametrize("b", range(3, 21))
def test_section_grammar_every_transition(a: int, b: int) -> None:
    machine = LiteralMachine.section(a, b)
    h = b + 4
    effects = (
        terminal_effect(h) if a == 0 and b & 1 else kernel(h & 1, 1).apply(h, a)[2:]
    )
    words = [sweep(j) for j in range(b // 2 - 1)] + [section_suffix(a, b)]
    for word in words:
        for port, count in word:
            for _ in range(count):
                assert port == 2 * machine.state + int(machine.head in machine.ones)
                before = machine.time, machine.head, set(machine.ones)
                event = machine.step()
                if port == 10:
                    assert event is None and machine.halted
                    assert (machine.time, machine.head, machine.ones) == before
                else:
                    assert event is not None
    assert (machine.left, machine.right) == effects
    if not machine.halted:
        successor_a = a - 1 if b & 1 else a + 2
        successor_b = 3 * (b // 2) + 3 if b & 1 else 3 * (b // 2) + 2
        separator = -1
        assert machine.state == 4
        assert machine.head == separator + successor_b + 1
        assert machine.ones == (
            set(range(separator - successor_a, separator))
            | set(range(separator + 1, separator + successor_b + 1))
        )


def test_cylinder_composition_and_roof_against_scalar() -> None:
    rng = Random(912)
    engine = CylinderEngine(max_cache_entries=128)
    for _ in range(100):
        width = rng.randrange(1, 65)
        h = rng.getrandbits(width + 5) + 8
        a = 3 * width
        block = engine.cylinder(h % (1 << width), width)
        x, balance, left, right = h, a, 0, 0
        for _ in range(width):
            k = (x - 4) // 2
            if x & 1:
                ticks, displacement = 3 * k * k + 12 * k + 5, k + 1
                balance -= 1
            else:
                ticks, displacement = 2 * balance + 3 * k * k + 12 * k + 11, k + 1
                balance += 2
            left += (ticks - displacement) // 2
            right += (ticks + displacement) // 2
            x = x + x // 2
        assert block.apply(h, a) == (x, balance, left, right)
    assert engine.ledger.counters["cache_evictions"] > 0
    assert all(item.accounting_delta == 0 for item in engine.ledger.inventory())


def test_cylinder_association_and_safety() -> None:
    a, b, c = kernel(13, 4), kernel(3, 3), kernel(1, 2)
    assert a.then(b).then(c) == a.then(b.then(c))
    with pytest.raises(ValueError, match="safe admitted"):
        kernel(1, 1).apply(7, 0)
    assert sum(terminal_effect(7)) == 11


@pytest.mark.parametrize("returns", range(7))
@pytest.mark.parametrize("sign,time_sign", ((1, 1), (-1, 1), (-1, -1)))
def test_literal_spacetime_and_tape(returns: int, sign: int, time_sign: int) -> None:
    result = run(returns)
    machine = LiteralMachine()
    width, time_width, modulus = 3, 4, 7
    ports = [[0] * 12 for _ in range(12)]
    moments = [[0] * 3 for _ in range(2)]
    for _ in range(result.physical_ticks):
        event = machine.step()
        assert event is not None
        for order in range(3):
            moments[int(move(event.port) > 0)][order] += integer_binomial(
                event.head, order
            )
        zturn, zslot = divmod(event.head, width)
        uturn, uslot = divmod(event.time, time_width)
        factor = (-1 if sign == -1 and zturn & 1 else 1) * (
            -1 if time_sign == -1 and uturn & 1 else 1
        )
        ports[event.port][zslot * time_width + uslot] = (
            ports[event.port][zslot * time_width + uslot] + factor
        ) % modulus
    assert (machine.left, machine.right) == (result.left, result.right)
    assert (
        ports
        == SpaceTimeProjection(
            result, width, time_width, sign, time_sign, modulus, 1000000
        ).evaluate()["typed_ports"]
    )
    actual_moments = directional_hasse(result, 2, modulus)
    assert actual_moments["left"] == [x % modulus for x in moments[0]]
    assert actual_moments["right"] == [x % modulus for x in moments[1]]
    tape = {
        x: 3 if x in machine.ones else 2
        for x in range(machine.visited_min, machine.visited_max + 1)
    }
    assert tape == {x: p for lo, hi, p in tape_intervals(result) for x in range(lo, hi)}
    expected = [0] * width
    for x, p in tape.items():
        turns, slot = divmod(x, width)
        expected[slot] += p * (-1 if sign == -1 and turns & 1 else 1)
    assert tape_projection(result, width, sign, modulus).coefficients == tuple(
        x % modulus for x in expected
    )
    assert tape_hasse(result, 4, modulus) == tuple(
        sum(p * integer_binomial(x, k) for x, p in tape.items()) % modulus
        for k in range(5)
    )


def test_sweep_period_compression_and_failure_cleanup() -> None:
    result = run(32)
    observation = SpaceTimeProjection(result, 2, 2, -1, 1, 3, 100000).evaluate()
    sampled = observation["sampled_sweep_classes"]
    assert isinstance(sampled, int) and sampled < 32 * 12
    assert result.physical_ticks > 10**10
    before = result.ledger.nodes
    with pytest.raises(ValueError, match="budget"):
        SpaceTimeProjection(result, 2, 2, -1, 1, 257, 1).evaluate()
    assert result.ledger.nodes == before


def test_tape_hasse_authenticates_once_for_all_orders(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    result = run(64)
    original = Run.require_source
    calls = 0

    def counted(self: Run) -> None:
        nonlocal calls
        calls += 1
        original(self)

    monkeypatch.setattr(Run, "require_source", counted)
    assert len(tape_hasse(result, 8, 257)) == 9
    assert calls == 1


def test_directional_hasse_degree_eight_keeps_signed_sweep_geometry() -> None:
    # Includes reflected negative coordinates and adjacent equal-direction
    # control ports. Values were obtained from the independent ungrouped
    # event-interval formula before direction-run normalization.
    result = run(16)
    observed = directional_hasse(result, 8, 257)
    assert observed["left"] == [152, 182, 148, 177, 55, 123, 128, 148, 37]
    assert observed["right"] == [155, 33, 119, 59, 253, 127, 1, 147, 147]


def test_tangent_is_bound_and_full_match_requires_refinement() -> None:
    result = run(0)
    first = tangent(result, 1)
    assert first["resolved"] is False and first["required_next_precision"] == 7
    second = tangent(result, 8)
    assert second["gap"] == 1
    with pytest.raises(ValueError, match="unbound"):
        tangent(object.__new__(Run), 8)
    assert tangent(run(1), 8)["consumed_centered_odd_events"] == 1


@pytest.mark.parametrize(
    "kind",
    (
        "temporal.clock",
        "spatial.tape",
        "arithmetic.hasse",
        "arithmetic.tropical",
        "arithmetic.twisted",
        "arithmetic.modular",
        "temporal.spacetime",
        "arithmetic.mahler",
        "arithmetic.hensel",
    ),
)
def test_cli_real_execution(kind: str, capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "4",
                "--no-value",
                "--info",
                kind,
                "--info",
                "metrics",
                "--format",
                "json",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    output = info[kind]
    if kind == "arithmetic.modular":
        output = output["views"]["endpoint"]["value"]
    assert output["completed_returns"] == 4
    assert output["nonhalting_certified"] is False
    assert (
        info["metrics"]["execution_metrics"]["observations"]["arithmetic_returns"] == 4
    )
    assert "work_counters" not in output


def test_cli_factor_and_source_rejection(capsys: pytest.CaptureFixture[str]) -> None:
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "4",
                "--no-value",
                "--info",
                "arithmetic.factor",
                "--spatial-width",
                "3",
                "--modulus",
                "9",
                "--format",
                "json",
            ]
        )
        == 0
    )
    data = json.loads(capsys.readouterr().out)["info"]["arithmetic.factor"]["value"]
    assert data["factor"] == 3 and data["factor_target"] == 9
    with pytest.raises(SystemExit) as rejected:
        main(["antihydra", "--nth", "1", "--seed", "7"])
    assert rejected.value.code == 2
    assert main(["antihydra", "--nth", "5000"]) == 2


@pytest.mark.parametrize(
    "kinds",
    (
        ("arithmetic.factor", "spatial.tape"),
        ("spatial.tape", "arithmetic.factor"),
        ("arithmetic.twisted", "arithmetic.factor", "spatial.tape"),
        ("spatial.tape", "arithmetic.twisted", "arithmetic.factor"),
    ),
)
def test_combined_tape_and_factor_share_one_projection(
    kinds: tuple[str, ...],
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import asdict

    import number_compiler.api.antihydra_observation as observation
    import number_compiler.sequences.antihydra.observers as observers
    from number_compiler.arithmetic.polynomials.twisted_observer import (
        TwistedCylinderProjection,
    )

    common = [
        "antihydra",
        "--nth",
        "4",
        "--no-value",
        "--spatial-width",
        "3",
        "--modulus",
        "9",
        "--format",
        "json",
    ]
    expected = {}
    for kind in kinds:
        assert main([*common, "--info", kind]) == 0
        expected[kind] = json.loads(capsys.readouterr().out)["info"][kind]

    original = observers.tape_projection
    calls = 0
    projections_serialized = 0

    def counted(result: Run, width: int, sign: int, modulus: int) -> object:
        nonlocal calls
        calls += 1
        return original(result, width, sign, modulus)

    def projection_fields(value: object) -> dict[str, object]:
        assert isinstance(value, TwistedCylinderProjection)
        nonlocal projections_serialized
        projections_serialized += 1
        return asdict(value)

    monkeypatch.setattr(observers, "tape_projection", counted)
    monkeypatch.setattr(observation, "asdict", projection_fields)
    arguments = [part for kind in kinds for part in ("--info", kind)]
    assert main([*common, *arguments]) == 0
    actual = json.loads(capsys.readouterr().out)["info"]
    assert actual == expected
    assert calls == 1
    assert projections_serialized == 1


def test_tape_only_does_not_compute_factor_support(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.polynomials.twisted_observer import (
        TwistedCylinderProjection,
    )

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("tape-only demand computed factor support")

    monkeypatch.setattr(TwistedCylinderProjection, "support", forbidden)
    assert (
        main(
            [
                "antihydra",
                "--nth",
                "4",
                "--no-value",
                "--info",
                "spatial.tape",
                "--format",
                "json",
            ]
        )
        == 0
    )
    assert capsys.readouterr().out


def test_certificate_checks_arithmetic_and_source_coverage() -> None:
    one, zero = Fraction(1), Fraction(0)
    check_implication([(one, zero, zero)], (2 * one, zero, zero), [2])
    with pytest.raises(ValueError, match="negative"):
        check_implication([(one, zero, zero)], (-one, zero, zero), [-1])
    with pytest.raises(ValueError, match="match"):
        check_implication([(one, zero, zero)], (zero, one, zero), [1])
    with pytest.raises(ValueError, match="schema"):
        verify({"nonhalting_certified": True, "safe_steps": 1000000})
    with pytest.raises(ValueError, match="both next"):
        malformed_certificate: dict[str, object] = {
            "schema": "antihydra-affine-charts-v1",
            "source": "blank",
            "machine_sha256": MACHINE_SHA256,
            "bits": 1,
            "initial": 0,
            "charts": [{"residue": 0, "inequalities": [], "branches": []}],
        }
        verify(malformed_certificate)


def test_refinement_rejects_other_source_failures() -> None:
    from devtools.experiments.antihydra.barrier_search import candidate_failure

    for bits in (2, 4, 6):
        evidence = candidate_failure(bits, 32, 10000)
        assert evidence["status"] == "SPURIOUS_SOURCE_PATH"
        assert evidence["source_8_admitted"] is False


def test_repeated_antihydra_factor_and_tape_work_accumulates() -> None:
    from number_compiler.api.antihydra_observation import AntihydraRunKind, observe_run
    from number_compiler.resources.metric_keys import antihydra as keys
    from number_compiler.resources.metric_keys.api import FACTOR_GCD_QUERIES
    from number_compiler.sequences.antihydra.support import tape_intervals

    result = run(2)
    width = 2
    intervals = tape_intervals(result)
    expected_cells = sum(min(hi - lo, width) for lo, hi, _ in intervals)
    for count in (1, 2):
        observe_run(
            result, kind=AntihydraRunKind.FACTOR, modulus=3, width=width, sign=1
        )
        assert result.ledger.counters[FACTOR_GCD_QUERIES] == count
        assert (
            result.ledger.counters[keys.TAPE_PROJECTION_CELLS] == count * expected_cells
        )


def test_raw_suffix_admission_precedes_term_and_output_work(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("raw suffix crossed the admission boundary")

    monkeypatch.setattr(
        "number_compiler.api.cli_context.QueryContext.raw_projected_term", forbidden
    )
    args = [
        "antihydra",
        "--nth",
        "11",
        "--no-value",
        "--info",
        "arithmetic.raw-suffix",
        "--format",
        "json",
    ]
    assert main(args) == 0
    packet = json.loads(capsys.readouterr().out)["info"]["arithmetic.raw-suffix"]
    assert packet["digits"] == "5859375" and packet["outgoing_carry"] == 8
    monkeypatch.setattr(
        "number_compiler.sequences.antihydra.mahler_raw_suffix.raw_suffix_action",
        forbidden,
    )
    assert main([*args, "--max-output-bits", "127"]) == 2
    assert_json_budget_refusal(capsys, "--max-output-bits")

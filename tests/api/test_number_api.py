from __future__ import annotations

import json
from typing import Never

import pytest

import number_compiler.sequences.reverse_add.carry_boundary.digits as reverse_digits
from number_compiler.api.cli import main as cli_main
from number_compiler.api.number_api import (
    NumberCompiler,
    PoweredProjectionMetrics,
    PoweredReverseAddTermPayload,
)
from number_compiler.api.query_types import (
    CollatzTermQuery,
    FermatTermQuery,
    MersenneTermQuery,
    PrimeTermQuery,
    ReverseAddTermQuery,
)
from tests.sequences.reverse_add.support.reverse_cutover import (
    assert_q19_output_authority,
)
from tests.support.oeis import oeis_rows
from tests.support.power_assertions import assert_collatz_radices


def test_nth_terms_are_exact_across_all_canonical_families() -> None:
    c = NumberCompiler()
    reverse_add = dict(oeis_rows("A006960"))
    seed = reverse_add[0]
    assert c.nth(ReverseAddTermQuery(0, seed=seed)) == seed
    assert c.nth(ReverseAddTermQuery(5, seed=seed)) == reverse_add[5]
    assert c.nth(ReverseAddTermQuery(5, seed=seed, base=10)) == reverse_add[5]
    assert_collatz_radices(c)
    primes = dict(oeis_rows("A000040"))
    assert c.nth(PrimeTermQuery(10, start=2)) == primes[10 + 1]
    start = 100
    primes_at_or_after_start = [prime for prime in primes.values() if prime >= start]
    assert c.nth(PrimeTermQuery(0, start=start)) == primes_at_or_after_start[0]
    assert c.nth(PrimeTermQuery(3, start=start)) == primes_at_or_after_start[3]
    fermat_values = dict(oeis_rows("A000215"))
    mersenne_values = dict(oeis_rows("A000225"))
    assert c.nth(FermatTermQuery(0)) == fermat_values[0]
    assert c.nth(FermatTermQuery(4)) == fermat_values[4]
    assert c.nth(MersenneTermQuery(13)) == mersenne_values[13]


def test_projection_phase_does_not_materialize_formula_terms(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("materialization entered projection phase")

    monkeypatch.setattr(
        "number_compiler.hashlife.execution.evaluator.materialize_values", forbidden
    )
    c = NumberCompiler()
    r = c.project(ReverseAddTermQuery(16, seed=196, base=10))
    z = c.project(CollatzTermQuery(32, seed=27, radix=2))
    # Both iterative families now construct source-independent binary-powered
    # operators.  Endpoint execution is deferred until a digit/value is asked
    # for; no orbit is replayed during projection construction.
    assert isinstance(r.metrics, PoweredProjectionMetrics)
    assert isinstance(z.metrics, PoweredProjectionMetrics)
    assert not hasattr(r.metrics, "projection_work")
    assert not hasattr(z.metrics, "projection_work")
    assert z.metrics.construction_steps <= 2 * (32).bit_length()
    assert not hasattr(r.metrics, "raw_squarings")
    assert not hasattr(z.metrics, "raw_squarings")


def test_special_term_projection_is_direct_and_has_no_raw_squaring() -> None:
    c = NumberCompiler()
    f = c.project(FermatTermQuery(20))
    m = c.project(MersenneTermQuery(100_000))
    assert not hasattr(f.metrics, "projection_work")
    assert not hasattr(m.metrics, "projection_work")
    assert not hasattr(f.metrics, "raw_squarings")
    assert not hasattr(m.metrics, "raw_squarings")
    assert f.metrics.descriptor_bits <= 8
    assert m.metrics.descriptor_bits <= 17
    assert f.symbolic == "2^(2^20)+1"
    assert m.symbolic == "2^100000-1"


def test_output_cap_applies_only_when_materializing() -> None:
    term = NumberCompiler().project(FermatTermQuery(20))
    assert term.estimated_bit_length == (1 << 20) + 1
    with pytest.raises(ValueError):
        term.materialize(max_bits=1024)


def test_cli_value_symbolic_json_and_family_alias(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert cli_main(["reverse-add", "--seed", "196", "--nth", "5"]) == 0
    assert capsys.readouterr().out.strip() == "52514"

    assert cli_main(["fermat", "--nth", "20", "--format", "symbolic"]) == 0
    assert capsys.readouterr().out.strip() == "2^(2^20)+1"

    assert (
        cli_main(["prime", "--nth", "10", "--format", "json", "--info", "metrics"]) == 0
    )
    obj = json.loads(capsys.readouterr().out)
    assert obj["value"] == "31"
    assert obj["info"]["metrics"]["projection_work"] > 0


def test_cli_rejects_missing_seed(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli_main(["collatz", "--nth", "4"]) == 2
    assert "requires --seed" in capsys.readouterr().err


def test_reverse_add_growth_projection_uses_boundary_phase_only(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("orbit/carry construction entered growth-only projection")

    monkeypatch.setattr(reverse_digits, "reverse_add_nth_formula", forbidden)
    c = NumberCompiler()
    state = c.project_reverse_add_growth_state(196, base=10)
    assert (state.boundary_offset, state.relation, state.growth) == (0, -1, 0)
    assert c.project_reverse_add_boundary_phase(196, base=10) == -1
    assert c.project_reverse_add_growth(196, base=10) == 0
    assert c.project_reverse_add_growth_state(99, base=10).growth == 1
    assert c.project_reverse_add_boundary_phase(10989, base=10) in (-1, 0, 1)


def test_single_digit_projection_never_materializes_the_full_word(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError(
            "full digit materialization entered single-digit projection"
        )

    monkeypatch.setattr(
        "number_compiler.hashlife.execution.evaluator.materialize_values", forbidden
    )
    c = NumberCompiler()

    # Sparse special sources answer arbitrary positions directly from their
    # source descriptors, including enormous Fermat endpoints.
    assert c.project_digit(FermatTermQuery(20), 0) == 1
    assert c.project_digit(FermatTermQuery(20), 123456) == 0
    assert c.project_digit(FermatTermQuery(20), 1 << 20) == 1
    assert c.project_digit(MersenneTermQuery(100_000), 99_999) == 1

    # Formula families evaluate only the requested position rather than calling
    # materialize_values on the complete term.
    term = c.project(ReverseAddTermQuery(5, seed=196, base=10))
    assert isinstance(term.payload, PoweredReverseAddTermPayload)
    assert term.payload.term.published_workspace is None
    assert term.digit(0) == 4
    assert_q19_output_authority(term.payload.term)
    assert c.project_digit(ReverseAddTermQuery(5, seed=196, base=10), 0) == 4


def test_reverse_payload_digit_publishes_q19_owner() -> None:
    projected = NumberCompiler().project(ReverseAddTermQuery(5, seed=196, base=10))
    assert isinstance(projected.payload, PoweredReverseAddTermPayload)
    payload = projected.payload
    assert payload.term.published_workspace is None
    payload.power_metrics()
    assert payload.term.published_workspace is None

    assert payload.digit(0) == 4
    assert_q19_output_authority(payload.term)


@pytest.mark.parametrize("through_payload", [False, True])
def test_negative_reverse_digit_rejects_before_authority_or_workspace_allocation(
    through_payload: bool,
) -> None:
    projected = NumberCompiler().project(ReverseAddTermQuery(5, seed=196, base=10))
    assert isinstance(projected.payload, PoweredReverseAddTermPayload)
    term = projected.payload.term
    ledger_version = term.resource_ledger.mutation_version
    counters = dict(term.resource_ledger.counters)

    observer = projected.payload.digit if through_payload else projected.digit
    with pytest.raises(IndexError):
        observer(-1)

    assert term.published_workspace is None
    assert term.resource_ledger.mutation_version == ledger_version
    assert term.resource_ledger.counters == counters


def test_large_fermat_projection_keeps_public_width_symbolic(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.symbolic_extent import DyadicExtent

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("dyadic extent materialized during projection")

    monkeypatch.setattr(DyadicExtent, "materialize", forbidden)
    term = NumberCompiler().project(FermatTermQuery(1_000_000))
    assert term.estimated_bit_length == DyadicExtent(1_000_000, 1)
    assert term.metrics.width == DyadicExtent(1_000_000, 1)
    assert term.digit(0) == 1
    assert term.digit(1) == 0


def test_native_binary_special_output_skips_integer_materialization(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.cli_render import render_value
    from number_compiler.sequences.power_numbers.numbers import (
        FermatNumberSpec,
        MersenneNumberSpec,
    )

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        raise AssertionError("special integer materialized for native binary output")

    monkeypatch.setattr(FermatNumberSpec, "materialize", forbidden)
    monkeypatch.setattr(MersenneNumberSpec, "materialize", forbidden)
    compiler = NumberCompiler()
    assert (
        render_value(compiler.project(FermatTermQuery(4)), output_base=2, max_bits=32)
        == bin(65537)[2:]
    )
    assert (
        render_value(
            compiler.project(MersenneTermQuery(13)), output_base=2, max_bits=32
        )
        == "1" * 13
    )


def test_unavailable_projection_metrics_do_not_report_prime_work(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        cli_main(["fermat", "--nth", "6", "--format", "json", "--info", "metrics"]) == 0
    )
    metrics = json.loads(capsys.readouterr().out)["info"]["metrics"]
    assert metrics["schema_version"] == 9
    assert "raw_squarings" not in metrics
    assert "raw_squarings_scope" not in metrics
    assert "prime_block_compilations" not in metrics
    assert "prime_scheduler_counters" not in metrics
    assert "construction_steps" not in metrics
    assert "construction_steps_scope" not in metrics

    assert (
        cli_main(
            [
                "fermat",
                "--nth",
                "6",
                "--format",
                "json",
                "--no-value",
                "--info",
                "metrics",
                "--info",
                "number-theory.primality",
            ]
        )
        == 0
    )
    info = json.loads(capsys.readouterr().out)["info"]
    assert "raw_squarings" not in info["metrics"]
    assert (
        info["number-theory.primality"]["certificate"]["specialization_raw_squarings"]
        == 17
    )


def test_execution_metrics_snapshot_uses_existing_source_without_running_it() -> None:
    from number_compiler.api.cli_render import metrics_json
    from number_compiler.api.query_types import FiveReverseTermQuery
    from number_compiler.api.reverse_payloads import FiveReverseTermPayload
    from number_compiler.resources.temporal_diagnostics import temporal_diagnostics_json

    term = NumberCompiler().project(FiveReverseTermQuery(128, seed=196))
    assert isinstance(term.payload, FiveReverseTermPayload)
    ledger = term.payload.term.resource_ledger
    before = dict(ledger.counters)
    cold = term.execution_metrics()
    assert cold is not None
    assert dict(ledger.counters) == before
    assert cold.construction.five_reverse_work is None

    assert term.materialize(max_bits=1000) > 0
    executed = dict(ledger.counters)
    hot = term.execution_metrics()
    assert hot is not None
    assert dict(ledger.counters) == executed
    assert hot.construction.five_reverse_work is not None
    work = dict(hot.construction.five_reverse_work)
    assert work["packed_executed_pairs"] > 0
    assert work["packed_logical_digit_reads"] > 0
    assert metrics_json(term)["execution_metrics"] == temporal_diagnostics_json(hot)
    assert dict(ledger.counters) == executed

    special = NumberCompiler().project(FermatTermQuery(6))
    assert special.execution_metrics() is None
    assert not hasattr(special.metrics, "raw_squarings")


@pytest.mark.parametrize(
    "args",
    [
        ["reverse-add", "--seed", "196"],
        ["2rev10", "--seed", "1"],
        ["5rev10", "--seed", "1"],
        ["collatz", "--seed", "27"],
        ["antihydra"],
        ["a367620"],
        ["fermat"],
        ["mersenne"],
        ["prime"],
    ],
)
def test_schema_nine_metrics_are_versioned_and_family_scoped(
    args: list[str], capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        cli_main(
            [
                *args,
                "--nth",
                "1",
                "--no-value",
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    metrics = packet["info"]["metrics"]
    assert packet["value"] is None
    assert metrics["schema_version"] == 9
    assert "raw_squarings" not in metrics
    assert "raw_squarings_scope" not in metrics
    assert "prime_request_allocations" not in metrics
    if args[0] != "prime":
        assert not any(key.startswith("prime_") for key in metrics)
    if args[0] in {"fermat", "mersenne", "prime"}:
        assert "execution_metrics" not in metrics

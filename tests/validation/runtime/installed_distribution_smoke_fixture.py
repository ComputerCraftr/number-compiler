"""Check installed production owners in an isolated wheel interpreter."""

from __future__ import annotations

import json
import sys
import sysconfig
from contextlib import redirect_stderr, redirect_stdout
from importlib.resources import files
from importlib.util import find_spec
from io import StringIO
from pathlib import Path
from typing import Never

import number_compiler as api


def _replace(owner: object, name: str, value: object) -> None:
    if isinstance(owner, type):
        type.__setattr__(owner, name, value)
    else:
        object.__setattr__(owner, name, value)


def _installed_cli(*args: str) -> tuple[int, str, str]:
    """Capture the installed entry once, with its real parser and registry."""
    from number_compiler.api.cli import main

    stdout, stderr = StringIO(), StringIO()
    with redirect_stdout(stdout), redirect_stderr(stderr):
        status = main(list(args))
    return status, stdout.getvalue(), stderr.getvalue()


def _lucas_cli_controls() -> None:
    """Exercise both installed rule families without lowering a huge word."""
    from unittest.mock import patch

    from number_compiler.api.elementary_payloads import LucasWordPayload

    for family, value in (("rule60", "15"), ("rule90", "85")):
        status, output, error = _installed_cli(family, "--nth", "3")
        assert (status, output.strip(), error) == (0, value, "")
        status, output, error = _installed_cli(
            family, "--nth", "3", "--format", "json", "--max-output-bits", "3"
        )
        refusal = json.loads(output)
        assert status == 2 and not error and refusal["status"] == "budget_exhausted"
        status, output, error = _installed_cli(
            family, "--nth-power10", "0", "--format", "json", "--info", "metrics"
        )
        packet = json.loads(output)
        assert (
            status == 0
            and not error
            and packet["info"]["metrics"]["index"]
            == {"encoding": "power10", "exponent": 0}
        )
    status, output, error = _installed_cli(
        "rule90", "--nth", "3", "--format", "symbolic", "--max-index-bits", "1"
    )
    assert status == 2 and not output and "max-index-bits" in error
    status, output, error = _installed_cli(
        "rule90",
        "--nth",
        "16",
        "--no-value",
        "--format",
        "json",
        "--info",
        "number-theory.primality",
        "--max-candidate-bits",
        "32",
    )
    assert status == 3 and not error
    assert (
        json.loads(output)["info"]["number-theory.primality"]["method"]
        == "fermat-candidate-budget"
    )
    status, output, error = _installed_cli(
        "rule90",
        "--nth",
        "64",
        "--no-value",
        "--format",
        "json",
        "--info",
        "number-theory.primality",
    )
    assert status == 3 and not error
    assert json.loads(output)["info"]["number-theory.primality"]["status"] == "unknown"
    huge = (1 << 100) | (1 << 90)
    with patch.object(
        LucasWordPayload, "materialize", side_effect=AssertionError("eager Lucas row")
    ):
        status, output, error = _installed_cli(
            "rule60",
            "--nth",
            str(huge),
            "--no-value",
            "--format",
            "json",
            "--info",
            "number-theory.factor",
        )
        assert status == 0 and not error
        factor = json.loads(output)["info"]["number-theory.factor"]
        assert factor["classification"] == "composite"
        assert factor["factor"] == {"family": "fermat", "index": 90}
        status, output, error = _installed_cli(
            "rule90", "--nth", str(huge), "--format", "symbolic"
        )
        assert (status, output.strip(), error) == (0, f"rule90[{huge}]", "")


def _scc_cli_controls() -> None:
    """Separate bounded candidate graphs from physical repeat authority."""
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse import (
        boundary_graph_observation as two,
    )
    from number_compiler.sequences.five_reverse import prefix_graph_observation as five

    with (
        patch.object(
            two, "boundary_graph_observation", wraps=two.boundary_graph_observation
        ) as two_graph,
        patch.object(
            five, "prefix_graph_observation", wraps=five.prefix_graph_observation
        ) as five_graph,
    ):
        for family in ("rule60", "rule90"):
            status, output, error = _installed_cli(family, "--nth", "3")
            assert status == 0 and output.strip() and not error
        assert two_graph.call_count == five_graph.call_count == 0
        for family, seed, scope, expected_states in (
            ("2rev10", "17781568", "candidate nonshrinking two-face graph", 9000),
            ("5rev10", "2580003", "conditional projected prefix menu", 170),
            ("collatz", "6", "Collatz CRT lift-bit selector", 155),
            ("reverse-add", "196", "decimal Q19 one-digit carry ports", 26),
        ):
            status, output, error = _installed_cli(
                family,
                "--seed",
                seed,
                "--nth",
                "0",
                "--no-value",
                "--format",
                "json",
                "--info",
                "temporal.scc",
            )
            assert status == 0 and not error
            packet = json.loads(output)["info"]["temporal.scc"]
            candidate = packet["candidate"]
            guard = packet["source_guard"]
            assert packet["execution_authority"] is False
            assert (
                candidate["scope"] == scope and candidate["states"] == expected_states
            )
            assert candidate["states"] <= candidate["state_bound"]
            assert candidate["edges"] <= candidate["edge_bound"]
            assert (
                candidate["work_bound"] > 0
                and candidate["physical_repeat_certified"] is False
            )
            assert guard["status"] == "available" and guard["repeat_certified"] is False
            if family == "2rev10":
                assert len(candidate["components"]) == 4
                assert guard["scope"] == "literal seed border"
            elif family == "collatz":
                assert guard["selector"]["kind"] == "guarded-path"
                assert guard["selector_admitted"] and guard["target"] == 3
            elif family == "reverse-add":
                assert candidate["borders"][guard["target"]] == [8, 7]
                assert guard["high_carry"] == 1 and guard["growth"] == 0
            else:
                assert candidate["initial"] == 258
                assert any(
                    258 in component["states"] for component in candidate["components"]
                )
                assert guard["scope"] == "literal seed finite two-step prefix"
        assert two_graph.call_count == five_graph.call_count == 1


def run() -> None:
    roots = tuple(
        Path(sysconfig.get_path(key)).resolve() for key in ("purelib", "platlib")
    )
    assert api.__file__ is not None
    assert any(Path(api.__file__).resolve().is_relative_to(root) for root in roots)
    assert all(hasattr(api, name) for name in api.__all__)
    _lucas_cli_controls()
    _scc_cli_controls()
    assert not hasattr(api, "ComposedBlockEffect")
    assert api.ReverseAddPoweredTerm(196, 0).digit(0) == 6
    for removed in ("classical_ceiling", "digit_power"):
        assert find_spec("number_compiler.sequences.power_numbers." + removed) is None
    assert find_spec("number_compiler.sequences.comma.forest_verifier") is None
    assert (
        not files("number_compiler")
        .joinpath("kernels/comma_prefix_v1.jsonl.gz")
        .is_file()
    )
    for removed in (
        "arithmetic.carry.decimal_jet_cylinder",
        "arithmetic.contracts.successor_congruence",
        "sequences.collatz.clocked_target_seam",
        "sequences.collatz.hensel_occurrence",
        "sequences.collatz.hensel_slabs",
        "sequences.comma.symbolic_return",
        "sequences.power_numbers.idempotent_output",
        "hashlife.execution.continuations.higher_input",
        "hashlife.actions.power",
        "hashlife.actions.native_power",
        "hashlife.execution.cascade",
        "hashlife.execution.cascade_power",
        "hashlife.execution.powered_local_codec",
        "hashlife.execution.temporal_leaf_diamond",
        "hashlife.execution.diamond_reverse_kernel",
        "hashlife.execution.diamond_reverse_expression",
        "hashlife.observation.diamond_parametric_query",
        "sequences.reverse_add.source_carry",
        "sequences.reverse_add.source_length",
        "sequences.reverse_add.factored_planes",
        "sequences.reverse_add.factored_carrier",
        "sequences.reverse_add.factored_power",
        "sequences.reverse_add.cocycle_carrier",
        "sequences.reverse_add.cocycle_temporal",
        "sequences.reverse_add.threshold_cocycle",
        "sequences.reverse_add.domain",
        "sequences.reverse_add.local_interface",
        "sequences.reverse_add.frobenius_sectors",
        "sequences.reverse_add.tile_sector_observation",
        "sequences.power_numbers.fermat_negacyclic_halo",
        "sequences.power_numbers.signed_terminal_halo",
        "sequences.power_numbers.source_halo",
        "resources.cocycle_temporal_payload_audit",
    ):
        assert find_spec("number_compiler." + removed) is None
    assert not any(
        name == "devtools" or name.startswith("devtools.") for name in sys.modules
    )
    from unittest.mock import patch

    from number_compiler.api.cli import main
    from number_compiler.hashlife.actions.field_actions import FieldCellActionID
    from number_compiler.hashlife.execution.field_executor import FieldImageCandidate
    from number_compiler.hashlife.execution.field_images import SourceCellID
    from number_compiler.sequences.reverse_add.execution.recursive_adapters import (
        ReverseRecursiveFieldAdapter,
    )
    from number_compiler.sequences.reverse_add.execution.recursive_cutover import (
        ReverseRecursiveTemporalCutover,
    )

    leaf_compile = ReverseRecursiveFieldAdapter.compile_completed

    def require_completed_children(
        self: ReverseRecursiveFieldAdapter,
        action: FieldCellActionID,
        source: SourceCellID,
    ) -> FieldImageCandidate:
        assert self.sources.resolve(source).level == 0, (
            "parent recompiled original source"
        )
        return leaf_compile(self, action, source)

    with patch.object(
        ReverseRecursiveFieldAdapter, "compile_completed", require_completed_children
    ):
        with patch.object(
            ReverseRecursiveTemporalCutover,
            "digit_image",
            side_effect=AssertionError("terminal image rebuilt"),
        ):
            reverse = api.ReverseAddPoweredTerm(196, 20)
            assert "".join(map(str, reversed(reverse.digits()))) == "70446464506"
    assert not any(
        name == "devtools" or name.startswith("devtools.") for name in sys.modules
    )
    from number_compiler.sequences.antihydra import runtime

    def forbidden_roof(*args: object, **kwargs: object) -> Never:
        raise AssertionError("arithmetic CLI requested physical execution")

    _replace(runtime, "physical_roof", forbidden_roof)
    _replace(runtime.AntihydraArithmeticTerm, "physical_run", forbidden_roof)
    original_arithmetic_result = runtime.AntihydraArithmeticTerm.result
    arithmetic_terms: list[runtime.AntihydraArithmeticTerm] = []

    def traced_arithmetic_result(
        self: runtime.AntihydraArithmeticTerm,
    ) -> runtime.ArithmeticResult:
        arithmetic_terms.append(self)
        return original_arithmetic_result(self)

    _replace(runtime.AntihydraArithmeticTerm, "result", traced_arithmetic_result)
    captured = StringIO()
    with redirect_stdout(captured):
        assert (
            main(
                [
                    "antihydra",
                    "--nth",
                    "64",
                    "--no-value",
                    "--info",
                    "arithmetic.hensel",
                    "--info",
                    "arithmetic.mahler",
                    "--info",
                    "metrics",
                    "--format",
                    "json",
                ]
            )
            == 0
        )
    arithmetic = json.loads(captured.getvalue())
    assert arithmetic["value"] is None
    for name in ("arithmetic.hensel", "arithmetic.mahler"):
        packet = arithmetic["info"][name]
        assert packet["guarded_physical_status"] == "not_requested"
    mahler_action = arithmetic["info"]["arithmetic.mahler"]["value"][
        "associated_action"
    ]
    assert mahler_action["first_failure"] == 2
    root_shell = mahler_action["root_shell"]
    assert root_shell["coordinate"] == "r_squared=theta=2*fractional_offset"
    assert root_shell["guard_squared"]["empty"]
    assert root_shell["radicand_offset"]["numerator"] < 0
    assert not mahler_action["all_time_claim"]
    assert arithmetic_terms and all(
        term is arithmetic_terms[0] for term in arithmetic_terms
    )
    mahler_work = arithmetic_terms[0].ledger.counters
    assert mahler_work.get("physical_roof_construction_requests", 0) == 0
    assert mahler_work["mahler_source_composed_image_reads"] == 1
    assert mahler_work.get("mahler_source_cylinder_compositions", 0) == 0
    mahler_metrics = arithmetic["info"]["metrics"]["execution_metrics"]
    assert mahler_metrics["schema_version"] == 9
    assert mahler_metrics["construction"]["source_image_adapter_registrations"] == 1
    assert mahler_metrics["construction"]["arithmetic_result_publications"] == 1
    assert mahler_metrics["projection"]["publications"] == 1
    assert "physical_roof_evaluations" not in mahler_metrics["observations"]
    assert mahler_metrics["observations"]["mahler_source_composed_image_reads"] == 1
    assert mahler_metrics["observations"]["mahler_associated_action_demands"] == 1
    assert mahler_metrics["observations"]["mahler_root_shell_projections"] == 1
    assert mahler_metrics["observations"]["mahler_root_shell_operand_bits"] > 0
    from number_compiler.sequences.collatz.admission.source_publisher import (
        CollatzPublishedPrefix,
        CollatzSourcePublisher,
    )

    original_publish = CollatzSourcePublisher.publish
    published_sources: list[tuple[CollatzSourcePublisher, CollatzPublishedPrefix]] = []

    def traced_publish(self: CollatzSourcePublisher) -> CollatzPublishedPrefix:
        published = original_publish(self)
        published_sources.append((self, published))
        return published

    _replace(CollatzSourcePublisher, "publish", traced_publish)
    try:
        captured = StringIO()
        with redirect_stdout(captured):
            assert (
                main(
                    [
                        "collatz",
                        "--events",
                        "5",
                        "--seed",
                        "27",
                        "--info",
                        "safety.execution",
                        "--format",
                        "json",
                    ]
                )
                == 0
            )
        safety = json.loads(captured.getvalue())["info"]["safety.execution"]
        assert safety["value"]["events"] == 5
        assert not safety["value"]["descended_below_source"]
        assert not safety["value"]["all_time_claim"]
        assert len(published_sources) == 1
        publisher, published = published_sources[0]
        assert published.discovered_events == 5
        assert publisher.ledger.counters["collatz_source_discovery_events"] == 5
        assert publisher.ledger.counters["collatz_saturated_event_reads"] == 5
    finally:
        _replace(CollatzSourcePublisher, "publish", original_publish)
    from number_compiler.hashlife.execution.dyadic_return_images import (
        DyadicReturnImageWorkspace as Images,
    )
    from number_compiler.hashlife.execution.dyadic_return_records import (
        DyadicAggregateSummary,
    )

    original_summary = Images.saturated_summary
    reuse_calls: list[dict[str, int]] = []

    def traced_summary(self: Images) -> DyadicAggregateSummary:
        summary = original_summary(self)
        reuse_calls.append(dict(self.ledger.counters))
        return summary

    _replace(Images, "saturated_summary", traced_summary)
    try:
        captured = StringIO()
        with redirect_stdout(captured):
            assert main(["collatz", "--nth", "1024", "--seed", str(1 << 4096)]) == 0
        assert captured.getvalue().strip() == str(1 << 3072)
        assert reuse_calls
        reuse = reuse_calls[-1]
        assert reuse["collatz_physical_temporal_run_actions"] == 1
        assert reuse["collatz_physical_temporal_zero_run_symbols"] == 1024
        assert reuse["collatz_physical_run_contraction_publications"] == 1
        assert reuse.get("collatz_physical_transient_leaf_steps", 0) == 0
        assert reuse.get("source_image_primitive_applications", 0) == 0
    finally:
        _replace(Images, "saturated_summary", original_summary)
    from number_compiler.api.number_api import PoweredCollatzTermPayload
    from number_compiler.sequences.collatz.execution.block_power import (
        PoweredCollatzTerm,
    )

    limb_seed = (1 << 512) + 27
    limb_expected = limb_seed
    for _ in range(129):
        limb_expected = (
            3 * limb_expected + 1 if limb_expected & 1 else limb_expected // 2
        )
    limb_term = PoweredCollatzTerm(limb_seed, 129)
    limb_payload = PoweredCollatzTermPayload(limb_term, 1 << 63)
    original_point: object = vars(PoweredCollatzTerm)["_point_symbol"]

    def forbidden_binary_point(*args: object, **kwargs: object) -> Never:
        raise AssertionError("installed limb expanded into binary point queries")

    _replace(PoweredCollatzTerm, "_point_symbol", forbidden_binary_point)
    try:
        assert limb_payload.digit(0) == limb_expected % (1 << 63)
        assert limb_payload.digit(0) == limb_expected % (1 << 63)
        assert limb_term.resource_ledger.counters["collatz_image_radix_demands"] == 1
    finally:
        _replace(PoweredCollatzTerm, "_point_symbol", original_point)
    api.NumberCompiler.clear_shared_cache()
    for high in (1, 3):
        germ_seed = (high << 200) + 931386509544713451
        germ_expected = germ_seed
        for _ in range(1000):
            germ_expected = (
                3 * germ_expected + 1 if germ_expected & 1 else germ_expected // 2
            )
        captured = StringIO()
        with redirect_stdout(captured):
            assert (
                main(
                    [
                        "collatz",
                        "--seed",
                        str(germ_seed),
                        "--nth",
                        "1000",
                        "--info",
                        "metrics",
                        "--format",
                        "json",
                    ]
                )
                == 0
            )
        packet = json.loads(captured.getvalue())
        assert packet["value"] == str(germ_expected)
        macro = packet["info"]["metrics"]["execution_metrics"]["macrocells"][0]
        assert macro["index_unit"] == "normalized_symbol"
    assert macro["occurrence"]["transported_hits"] >= 1
    api.NumberCompiler.clear_shared_cache()
    from number_compiler.sequences.antihydra.arithmetic_images import (
        AntihydraArithmeticImageWorkspace,
    )

    cold_cli = StringIO()
    arguments = ["antihydra", "--nth", "1024", "--info", "metrics", "--format", "json"]
    with redirect_stdout(cold_cli):
        assert main(arguments) == 0
    expected_cli = json.loads(cold_cli.getvalue())["value"]
    original_candidate = AntihydraArithmeticImageWorkspace.complete_composite_candidate
    original_run: object = vars(AntihydraArithmeticImageWorkspace)["_run_candidate"]
    _replace(
        AntihydraArithmeticImageWorkspace,
        "complete_composite_candidate",
        forbidden_binary_point,
    )
    _replace(
        AntihydraArithmeticImageWorkspace, "_run_candidate", forbidden_binary_point
    )
    try:
        warm_cli = StringIO()
        with redirect_stdout(warm_cli):
            assert main(arguments) == 0
        warm_packet = json.loads(warm_cli.getvalue())
        assert warm_packet["value"] == expected_cli
        warm_row = next(
            row
            for row in warm_packet["info"]["metrics"]["execution_metrics"]["macrocells"]
            if row["family"] == "antihydra"
        )
        assert warm_row["source_action"]["applied_parent_hits"] == 1
    finally:
        _replace(
            AntihydraArithmeticImageWorkspace,
            "complete_composite_candidate",
            original_candidate,
        )
        _replace(AntihydraArithmeticImageWorkspace, "_run_candidate", original_run)
    api.NumberCompiler.clear_shared_cache()
    print(
        json.dumps(
            {
                "python_version": list(sys.version_info[:3]),
                "public_exports": len(api.__all__),
                "collatz_endpoint": "passed",
                "installed_path": api.__file__,
                "arithmetic_cli_roof_poison": "passed",
                "homogeneous_run_cli_actions": reuse[
                    "collatz_physical_temporal_run_actions"
                ],
                "mahler_composed_image": "passed",
                "cross_seed_macrocells": "passed",
                "antihydra_digit_parent_reuse": "passed",
            }
        )
    )


if __name__ == "__main__":
    run()

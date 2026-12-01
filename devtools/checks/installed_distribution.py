"""Validate a built wheel in an isolated environment outside the source checkout."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import sysconfig
import tempfile
import zipfile
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import perf_counter

from devtools.checks.installed_environment import installed_environment
from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from devtools.checks.package_contracts import DEVELOPER_ROOTS
from number_compiler.api.family_registry import family_spec
from number_compiler.arithmetic.contracts.family_identity import family_id
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from number_compiler.kernels._native_build import EXTENSION_FLAGS
from number_compiler.kernels._native_build import (
    requested_extensions as requested_extensions,
)

_NATIVE_ROOT = Path("number_compiler/kernels")
_COMMA_REFERENCE_SHA256 = (
    "6b905a1bd72888bfef1bbea65d75c286a0a07e5652f3365a6bddd4a1f1011a5b"
)


def comma_installed_reference_cases(root: Path) -> tuple[tuple[int, int], ...]:
    """Read the pinned independent OEIS fixture for installed CLI checks."""
    source = root / "tests/support/oeis/b367620.txt"
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != _COMMA_REFERENCE_SHA256:
        raise ValueError("A367620 reference fixture checksum mismatch")
    selected = {1, 2, 5, 100, 20000}
    cases = tuple(
        (int(index), int(value))
        for index, value in (line.split() for line in raw.decode("ascii").splitlines())
        if int(index) in selected
    )
    if {index for index, _ in cases} != selected or len(cases) != len(selected):
        raise ValueError("A367620 reference fixture is missing selected indices")
    return cases


SOURCE_CYCLE_NATIVE_EXPORT = "comma/source-cycle-v4.json"
SOURCE_CYCLE_RELEASE_ASSET = "comma_source_cycle_v4.json"
_FERMAT_FOUR_NATIVE_EXPORT = "fermat-four-source-anchor-v1.json"


def verify_source_cycle_native_export(export_root: Path, packaged_asset: Path) -> str:
    """Bind the packaged navigation index and artifact to the exact native export."""
    from devtools.checks.comma_source_cycle_index import derive_source_cycle_index
    from number_compiler.sequences.comma.source_cycle_index import (
        INDEX_ASSET,
        decode_source_cycle_index,
    )

    native, native_digest = exact_native_payload(
        export_root, packaged_asset, SOURCE_CYCLE_NATIVE_EXPORT, "comma artifact"
    )
    from number_compiler.sequences.comma.source_cycle_store import (
        decode_source_cycle_release,
        registered_source_cycle_release,
    )

    admission = registered_source_cycle_release()
    if admission is None or admission.artifact_sha256 != native_digest:
        raise PermissionError(
            "source-cycle native export lacks its exact registered approval"
        )
    try:
        decoded = decode_source_cycle_release(
            native, native_digest, charge_work=lambda _amount: None
        )
    except (TypeError, ValueError) as error:
        raise ValueError(
            f"native source-cycle export violates its schema: {error}"
        ) from error
    if decoded.artifact_sha256 != native_digest:
        raise PermissionError("source-cycle decoded artifact identity changed")
    index = packaged_asset.with_name(Path(INDEX_ASSET).name).read_bytes()
    decode_source_cycle_index(index, native_digest)
    if index != derive_source_cycle_index(native):
        raise PermissionError(
            "packaged source-cycle index differs from the native export"
        )
    if registered_source_cycle_release() != admission:
        raise PermissionError(
            "source-cycle approval changed during export verification"
        )
    return native_digest


def _verify_fermat_four_native_export(export_root: Path, packaged_asset: Path) -> str:
    from number_compiler.sequences.power_numbers.fermat_order_witness import (
        decode_fermat_four_anchor,
    )

    native, digest = exact_native_payload(
        export_root, packaged_asset, _FERMAT_FOUR_NATIVE_EXPORT, "Fermat anchor"
    )
    decode_fermat_four_anchor(native)
    return digest


def fermat_four_native_export() -> NativeProofExport:
    from number_compiler.sequences.power_numbers.fermat_order_witness import (
        FERMAT_FOUR_ANCHOR_ASSET,
        FERMAT_FOUR_ANCHOR_SESSION,
        FERMAT_FOUR_ANCHOR_THEOREM,
    )

    return NativeProofExport(
        "fermat-four",
        FERMAT_FOUR_ANCHOR_SESSION,
        FERMAT_FOUR_ANCHOR_THEOREM,
        _FERMAT_FOUR_NATIVE_EXPORT,
        FERMAT_FOUR_ANCHOR_ASSET,
        _verify_fermat_four_native_export,
    )


def _verify_fermat_four_cli(stdout: str) -> None:
    from number_compiler.sequences.power_numbers.certificate import (
        FERMAT_FOUR_SIGNED_ROTATION_METHOD,
    )

    packet = string_keyed_mapping(json.loads(stdout)) or {}
    info = string_keyed_mapping(packet.get("info")) or {}
    primality = string_keyed_mapping(info.get("number-theory.primality")) or {}
    certificate = string_keyed_mapping(primality.get("certificate")) or {}
    if (
        packet.get("family") != "fermat"
        or packet.get("index") != 4
        or "value" not in packet
        or packet["value"] is not None
        or primality.get("status") != "prime"
        or primality.get("decided") is not True
        or primality.get("etale_ring_multiplications") != 0
        or certificate.get("family") != "fermat"
        or certificate.get("parameter") != 4
        or certificate.get("modulus_bits") != 17
        or certificate.get("method") != FERMAT_FOUR_SIGNED_ROTATION_METHOD
        or certificate.get("construction_raw_squarings") != 0
        or certificate.get("specialization_raw_squarings") != 0
        or certificate.get("carrier_states_enumerated") != 0
        or certificate.get("scalable_construction") is not True
    ):
        raise ValueError(
            "installed F4 primality did not use the checked signed rotation"
        )


def _report_stage(stage: str) -> None:
    """Keep the active wheel-verification phase visible to the run guard."""
    print(f"package-stage: {stage}", file=sys.stderr, flush=True)


def validate_wheel_contents(
    wheel: Path, source: Path, *, extensions: tuple[str, ...] = ()
) -> list[str]:
    """Reject stale build products and missing or changed package resources."""
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not set(extensions) <= EXTENSION_FLAGS.keys():
        raise ValueError("unknown native extension requested")
    binaries = {(_NATIVE_ROOT / (name + str(suffix))).as_posix() for name in extensions}
    if extensions and (not isinstance(suffix, str) or not suffix):
        raise ValueError("native wheel requires a known extension ABI")
    native_sources = {
        source / _NATIVE_ROOT / name
        for name in (
            "native_reverse",
            "native_cf",
            "native_collatz",
            "native_prime",
            "native_common",
        )
    }
    expected = {
        path.relative_to(source).as_posix(): path
        for path in (source / "number_compiler").rglob("*")
        if path.is_file()
        and "__pycache__" not in path.parts
        and path.name != ".DS_Store"
        and not path.name.startswith("._")
        and path.suffix not in (".so", ".pyd")
        and not (path.parent in native_sources and path.suffix in (".cpp", ".hpp"))
    }
    expected_names = set(expected) | binaries
    with zipfile.ZipFile(wheel) as archive:
        members = archive.namelist()
        if any(name.split("/")[0] in DEVELOPER_ROOTS for name in members):
            raise ValueError("developer or formal-proof files leaked into the wheel")
        if any(members.count(binary) > 1 for binary in binaries):
            raise ValueError(
                "wheel contains multiple copies of a requested native extension"
            )
        package_members = [
            name
            for name in members
            if name.startswith("number_compiler/") and not name.endswith("/")
        ]
        duplicates = sorted(
            name for name, count in Counter(package_members).items() if count > 1
        )
        if duplicates:
            raise ValueError(f"wheel contains duplicate package files: {duplicates}")
        packaged = set(package_members)
        if packaged != expected_names:
            raise ValueError(
                {
                    "extra_package_files": sorted(packaged - expected_names),
                    "missing_package_files": sorted(expected_names - packaged),
                }
            )
        for name, path in expected.items():
            if archive.read(name) != path.read_bytes():
                raise ValueError(f"wheel contains stale package content: {name}")
    return members


def verify_wheel(
    wheel: Path,
    *,
    python_executable: Path | None = None,
    extensions: tuple[str, ...] = (),
    source_cycle_native_export: Path | None = None,
) -> dict[str, object]:
    """Check package contents, resource admission, public imports, and the CLI.

    When a native export directory is provided, also bind its exact bytes.
    """
    wheel = wheel.resolve(strict=True)
    from devtools.paths import repository_root

    _report_stage("wheel-content-validation:start")
    members = validate_wheel_contents(
        wheel, repository_root() / "src", extensions=extensions
    )
    _report_stage("wheel-content-validation:complete")
    if "number_compiler/py.typed" not in members:
        raise ValueError("installed distribution has no typing marker")
    if any(name.startswith("number_compiler/kernels/base10_t2_") for name in members):
        raise ValueError("retired reverse/add proof-machine resource was packaged")
    from number_compiler.sequences.comma.source_cycle_index import INDEX_ASSET

    required_cycle_asset = f"number_compiler/kernels/{SOURCE_CYCLE_RELEASE_ASSET}"
    required_fermat_anchor = (
        f"number_compiler/{fermat_four_native_export().package_path}"
    )
    if not {required_cycle_asset, f"number_compiler/{INDEX_ASSET}"} <= set(members):
        raise ValueError(
            "installed distribution lacks the admitted source-cycle artifact"
        )
    if required_fermat_anchor not in members:
        raise ValueError("installed distribution lacks the F4 source anchor")
    from devtools.checks.antihydra_arithmetic_export import ASSET as antihydra_asset

    if f"number_compiler/{antihydra_asset}" not in members:
        raise ValueError(
            "installed distribution lacks the Antihydra arithmetic contract"
        )
    environment = installed_environment()
    with tempfile.TemporaryDirectory(
        prefix="number-compiler-wheel-check-"
    ) as directory:
        work = Path(directory)
        venv = work / "environment"
        _report_stage("venv-create:start")
        subprocess.run(
            [str(python_executable or sys.executable), "-m", "venv", str(venv)],
            check=True,
            env=environment,
            capture_output=True,
            text=True,
        )
        _report_stage("venv-create:complete")
        python = venv / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
        _report_stage("wheel-install:start")
        subprocess.run(
            [
                str(python),
                "-m",
                "pip",
                "install",
                "--no-deps",
                "--no-index",
                str(wheel),
            ],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        _report_stage("wheel-install:complete")
        subprocess.run(
            [
                str(python),
                "-I",
                str(
                    repository_root()
                    / "tests/validation/runtime/collatz_tile_installed_fixture.py"
                ),
            ],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        if extensions:
            subprocess.run(
                [
                    str(python),
                    "-I",
                    "-c",
                    "from number_compiler.kernels import " + ", ".join(extensions),
                ],
                cwd=work,
                env=environment,
                check=True,
                capture_output=True,
                text=True,
            )
        _report_stage("installed-oeis:start")
        from devtools.checks.installed_oeis import verify_installed_oeis

        verify_installed_oeis(
            python,
            venv,
            work,
            environment,
            comma_installed_reference_cases(repository_root()),
        )
        _report_stage("installed-oeis:complete")
        _report_stage("installed-smoke:start")
        smoke = subprocess.run(
            [
                str(python),
                "-I",
                "-c",
                """
import json
import sys
from contextlib import redirect_stdout
from io import StringIO
from importlib.util import find_spec
from importlib.resources import files
import number_compiler as api
assert all(hasattr(api, name) for name in api.__all__)
assert not hasattr(api, 'ComposedBlockEffect')
assert api.ReverseAddPoweredTerm(196, 0).digit(0) == 6
for removed in ('classical_ceiling', 'digit_power'):
    assert find_spec('number_compiler.sequences.power_numbers.' + removed) is None
assert find_spec('number_compiler.sequences.comma.forest_verifier') is None
assert not files('number_compiler').joinpath('kernels/comma_prefix_v1.jsonl.gz').is_file()
for removed in (
    'arithmetic.carry.decimal_jet_cylinder',
    'arithmetic.contracts.successor_congruence',
    'sequences.collatz.clocked_target_seam',
    'sequences.collatz.hensel_occurrence',
    'sequences.collatz.hensel_slabs',
    'sequences.comma.symbolic_return',
    'sequences.power_numbers.idempotent_output',
    'hashlife.execution.continuations.higher_input',
    'hashlife.actions.power',
    'hashlife.actions.native_power',
    'hashlife.execution.cascade',
    'hashlife.execution.cascade_power',
    'hashlife.execution.powered_local_codec',
    'hashlife.execution.temporal_leaf_diamond',
    'hashlife.execution.diamond_reverse_kernel',
    'hashlife.execution.diamond_reverse_expression',
    'hashlife.observation.diamond_parametric_query',
    'sequences.reverse_add.source_carry',
    'sequences.reverse_add.source_length',
    'sequences.reverse_add.factored_planes',
    'sequences.reverse_add.factored_carrier',
    'sequences.reverse_add.factored_power',
    'sequences.reverse_add.cocycle_carrier',
    'sequences.reverse_add.cocycle_temporal',
    'sequences.reverse_add.threshold_cocycle',
    'sequences.reverse_add.domain',
    'sequences.reverse_add.local_interface',
    'sequences.reverse_add.frobenius_sectors',
    'sequences.reverse_add.tile_sector_observation',
    'resources.cocycle_temporal_payload_audit',
):
    assert find_spec('number_compiler.' + removed) is None
assert not any(name == 'devtools' or name.startswith('devtools.') for name in sys.modules)
from number_compiler.api.cli import main
from unittest.mock import patch
from number_compiler.sequences.reverse_add.execution.recursive_cutover import (
    ReverseRecursiveTemporalCutover,
)
from number_compiler.sequences.reverse_add.execution.recursive_adapters import ReverseRecursiveFieldAdapter
leaf_compile = ReverseRecursiveFieldAdapter.compile_completed
def require_completed_children(self, action, source):
    assert self.sources.resolve(source).level == 0, 'parent recompiled original source'
    return leaf_compile(self, action, source)
with patch.object(ReverseRecursiveFieldAdapter, 'compile_completed', require_completed_children):
    with patch.object(ReverseRecursiveTemporalCutover, 'digit_image', side_effect=AssertionError('terminal image rebuilt')):
        reverse = api.ReverseAddPoweredTerm(196, 20)
        assert ''.join(map(str, reversed(reverse.digits()))) == '70446464506'
assert not any(name == 'devtools' or name.startswith('devtools.') for name in sys.modules)
from number_compiler.sequences.antihydra import runtime
def forbidden_roof(*args, **kwargs):
    raise AssertionError('arithmetic CLI requested physical execution')
runtime.physical_roof = forbidden_roof
runtime.AntihydraArithmeticTerm.physical_run = forbidden_roof
original_arithmetic_result = runtime.AntihydraArithmeticTerm.result
arithmetic_terms = []
def traced_arithmetic_result(self):
    arithmetic_terms.append(self)
    return original_arithmetic_result(self)
runtime.AntihydraArithmeticTerm.result = traced_arithmetic_result
captured = StringIO()
with redirect_stdout(captured):
    assert main(['antihydra', '--nth', '64', '--no-value', '--info', 'arithmetic.hensel', '--info', 'arithmetic.mahler', '--info', 'metrics', '--format', 'json']) == 0
arithmetic = json.loads(captured.getvalue())
assert arithmetic['value'] is None
for name in ('arithmetic.hensel', 'arithmetic.mahler'):
    packet = arithmetic['info'][name]
    assert packet['guarded_physical_status'] == 'not_requested'
mahler_action = arithmetic['info']['arithmetic.mahler']['value']['associated_action']
assert mahler_action['first_failure'] == 2
root_shell = mahler_action['root_shell']
assert root_shell['coordinate'] == 'r_squared=theta=2*fractional_offset'
assert root_shell['guard_squared']['empty']
assert root_shell['radicand_offset']['numerator'] < 0
assert not mahler_action['all_time_claim']
assert arithmetic_terms and all(term is arithmetic_terms[0] for term in arithmetic_terms)
mahler_work = arithmetic_terms[0].ledger.counters
assert mahler_work.get('physical_roof_construction_requests', 0) == 0
assert mahler_work['mahler_source_composed_image_reads'] == 1
assert mahler_work.get('mahler_source_cylinder_compositions', 0) == 0
mahler_metrics = arithmetic['info']['metrics']['execution_metrics']
assert mahler_metrics['schema_version'] == 8
assert mahler_metrics['construction']['source_image_adapter_registrations'] == 1
assert mahler_metrics['construction']['arithmetic_result_publications'] == 1
assert mahler_metrics['projection']['publications'] == 1
assert mahler_metrics['observations']['physical_roof_evaluations'] is None
assert mahler_metrics['observations']['mahler_source_composed_image_reads'] == 1
assert mahler_metrics['observations']['mahler_associated_action_demands'] == 1
assert mahler_metrics['observations']['mahler_root_shell_projections'] == 1
assert mahler_metrics['observations']['mahler_root_shell_operand_bits'] > 0
from number_compiler.sequences.collatz.admission.source_publisher import CollatzSourcePublisher
original_publish = CollatzSourcePublisher.publish
published_sources = []
def traced_publish(self):
    published = original_publish(self)
    published_sources.append((self, published))
    return published
CollatzSourcePublisher.publish = traced_publish
try:
    captured = StringIO()
    with redirect_stdout(captured):
        assert main(['collatz', '--events', '5', '--seed', '27', '--info', 'safety.execution', '--format', 'json']) == 0
    safety = json.loads(captured.getvalue())['info']['safety.execution']
    assert safety['value']['events'] == 5
    assert not safety['value']['descended_below_source']
    assert not safety['value']['all_time_claim']
    assert len(published_sources) == 1
    publisher, published = published_sources[0]
    assert published.discovered_events == 5
    assert publisher.ledger.counters['collatz_source_discovery_events'] == 5
    assert publisher.ledger.counters['collatz_saturated_event_reads'] == 5
finally:
    CollatzSourcePublisher.publish = original_publish
from number_compiler.hashlife.execution.dyadic_return_images import DyadicReturnImageWorkspace as Images
original_summary = Images.saturated_summary
reuse_calls = []
def traced_summary(self):
    summary = original_summary(self)
    reuse_calls.append(dict(self.ledger.counters))
    return summary
Images.saturated_summary = traced_summary
try:
    captured = StringIO()
    with redirect_stdout(captured):
        assert main(['collatz', '--nth', '1024', '--seed', str(1 << 4096)]) == 0
    assert captured.getvalue().strip() == str(1 << 3072)
    assert reuse_calls
    reuse = reuse_calls[-1]
    assert reuse['collatz_physical_temporal_run_actions'] == 1
    assert reuse['collatz_physical_temporal_zero_run_symbols'] == 1024
    assert reuse['collatz_physical_run_contraction_publications'] == 1
    assert reuse.get('collatz_physical_transient_leaf_steps', 0) == 0
    assert reuse.get('source_image_primitive_applications', 0) == 0
finally:
    Images.saturated_summary = original_summary
from number_compiler.api.number_api import PoweredCollatzTermPayload
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
limb_seed = (1 << 512) + 27
limb_expected = limb_seed
for _ in range(129):
    limb_expected = 3 * limb_expected + 1 if limb_expected & 1 else limb_expected // 2
limb_term = PoweredCollatzTerm(limb_seed, 129)
limb_payload = PoweredCollatzTermPayload(limb_term, 1 << 63)
original_point = PoweredCollatzTerm._point_symbol
def forbidden_binary_point(*args, **kwargs):
    raise AssertionError('installed limb expanded into binary point queries')
PoweredCollatzTerm._point_symbol = forbidden_binary_point
try:
    assert limb_payload.digit(0) == limb_expected % (1 << 63)
    assert limb_payload.digit(0) == limb_expected % (1 << 63)
    assert limb_term._ledger.counters['collatz_image_radix_demands'] == 1
finally:
    PoweredCollatzTerm._point_symbol = original_point
api.NumberCompiler.clear_shared_cache()
for high in (1, 3):
    germ_seed = (high << 200) + 931386509544713451
    germ_expected = germ_seed
    for _ in range(1000):
        germ_expected = 3 * germ_expected + 1 if germ_expected & 1 else germ_expected // 2
    captured = StringIO()
    with redirect_stdout(captured):
        assert main(['collatz', '--seed', str(germ_seed), '--nth', '1000', '--info', 'metrics', '--format', 'json']) == 0
    packet = json.loads(captured.getvalue())
    assert packet['value'] == str(germ_expected)
    macro = packet['info']['metrics']['execution_metrics']['macrocells'][0]
    assert macro['index_unit'] == 'normalized_symbol'
assert macro['occurrence']['transported_hits'] >= 1
api.NumberCompiler.clear_shared_cache()
from number_compiler.sequences.antihydra.arithmetic_images import AntihydraArithmeticImageWorkspace
cold_cli = StringIO()
arguments = ['antihydra', '--nth', '1024', '--info', 'metrics', '--format', 'json']
with redirect_stdout(cold_cli):
    assert main(arguments) == 0
expected_cli = json.loads(cold_cli.getvalue())['value']
original_candidate = AntihydraArithmeticImageWorkspace.complete_composite_candidate
original_run = AntihydraArithmeticImageWorkspace._run_candidate
AntihydraArithmeticImageWorkspace.complete_composite_candidate = forbidden_binary_point
AntihydraArithmeticImageWorkspace._run_candidate = forbidden_binary_point
try:
    warm_cli = StringIO()
    with redirect_stdout(warm_cli):
        assert main(arguments) == 0
    warm_packet = json.loads(warm_cli.getvalue())
    assert warm_packet['value'] == expected_cli
    warm_row = next(row for row in warm_packet['info']['metrics']['execution_metrics']['macrocells'] if row['family'] == 'antihydra')
    assert warm_row['source_action']['applied_parent_hits'] == 1
finally:
    AntihydraArithmeticImageWorkspace.complete_composite_candidate = original_candidate
    AntihydraArithmeticImageWorkspace._run_candidate = original_run
api.NumberCompiler.clear_shared_cache()
print(json.dumps({'python_version': list(sys.version_info[:3]), 'public_exports': len(api.__all__), 'collatz_endpoint': 'passed', 'installed_path': api.__file__, 'arithmetic_cli_roof_poison': 'passed', 'homogeneous_run_cli_actions': reuse['collatz_physical_temporal_run_actions'], 'mahler_composed_image': 'passed', 'cross_seed_macrocells': 'passed', 'antihydra_digit_parent_reuse': 'passed'}))
""",
            ],
            cwd=work,
            env=environment,
            check=False,
            capture_output=True,
            text=True,
        )
        if smoke.returncode:
            print(smoke.stdout, end="")
            print(smoke.stderr, end="", file=sys.stderr)
            smoke.check_returncode()
        _report_stage("installed-smoke:complete")
        _report_stage("installed-source-cycle:start")
        fixture = (
            repository_root()
            / "tests/validation/runtime/comma_source_cycle_installed_fixture.py"
        )
        fixture_arguments = [str(python), "-I", str(fixture)]
        if source_cycle_native_export is not None:
            fixture_arguments.append(
                str(source_cycle_native_export.resolve(strict=True))
            )
        subprocess.run(
            fixture_arguments,
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        _report_stage("installed-source-cycle:complete")
        _report_stage("installed-antihydra-contract:start")
        antihydra_fixture = (
            repository_root()
            / "tests/validation/antihydra/antihydra_arithmetic_installed_fixture.py"
        )
        subprocess.run(
            [str(python), "-I", str(antihydra_fixture)],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        _report_stage("installed-antihydra-contract:complete")
        _report_stage("installed-cli-contracts:start prime")
        cli = subprocess.run(
            [
                str(python),
                "-I",
                "-m",
                "number_compiler",
                "prime",
                "--nth",
                "0",
                "--format",
                "json",
            ],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        result = string_keyed_mapping(json.loads(cli.stdout))
        if result is None or result.get("value") != "2":
            raise ValueError("installed CLI returned another prime result")
        _report_stage("installed-cli-contracts:mersenne-factor")
        factor_cli = subprocess.run(
            [
                str(python),
                "-I",
                "-m",
                "number_compiler",
                "mersenne",
                "--nth",
                "11",
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        factor = string_keyed_mapping(json.loads(factor_cli.stdout))
        info = string_keyed_mapping(factor.get("info")) if factor is not None else None
        primality = (
            string_keyed_mapping(info.get("number-theory.primality"))
            if info is not None
            else None
        )
        witness = (
            string_keyed_mapping(info.get("number-theory.factor"))
            if info is not None
            else None
        )
        if (
            primality is None
            or primality.get("status") != "composite"
            or witness is None
            or witness.get("factor_witness") != 23
        ):
            raise ValueError("installed CLI did not print the checked M11 factor")
        _report_stage("installed-cli-contracts:complete")
        commands: list[tuple[list[str], int, str | None]] = [
            (
                ["reverse-add", "--seed", "89", "--first-palindrome-within", "24"],
                0,
                "24",
            ),
            (["2rev10", "--seed", "22", "--first-palindrome-within", "0"], 0, "none"),
            (["prime", "--nth-power10", "0"], 0, "3"),
            (["reverse-add", "--seed", "196", "--nth-power10", "0"], 0, "887"),
            (["2rev10", "--seed", "10", "--nth", "0"], 0, "10"),
            (["2rev10", "--seed", "10", "--nth-power10", "0"], 0, "2"),
            (
                [
                    "2rev10",
                    "--seed",
                    "196",
                    "--nth",
                    "64",
                    "--no-value",
                    "--info",
                    "spatial.stencil",
                    "--info",
                    "temporal.bank",
                    "--info",
                    "temporal.closed-form",
                    "--info",
                    "spatial.pair-bank",
                ],
                0,
                "",
            ),
            (["reverse-add", "--nth-power10", "0", "--seed", "1"], 0, "2"),
            (["collatz", "--nth-power10", "6", "--seed", "27"], 0, "4"),
            (["antihydra", "--nth-power10", "0"], 0, "12"),
            (["fermat", "--nth-power10", "0"], 0, "5"),
            (["mersenne", "--nth-power10", "0"], 0, "1"),
            (["a367620", "--nth-power10", "0"], 0, "20"),
            (
                ["collatz", "--nth-power10", "1000000000", "--max-index-bits", "20"],
                2,
                "",
            ),
            (["prime", "--nth", "10", "--info", "metrics"], 0, "31"),
            (["prime", "--nth", "10", "--max-prime-states", "1"], 2, ""),
            (["reverse-add", "--seed", "196", "--nth", "0"], 0, "196"),
            (["reverse-add", "--seed", "196", "--nth", "2"], 0, "1675"),
            (["reverse-add", "--seed", "196", "--nth", "20"], 0, "70446464506"),
            (
                ["reverse-add", "--seed", "196", "--nth", "128"],
                0,
                "4431637520621652749397876519890256677940462572161148460244",
            ),
            (["reverse-add", "--seed", "1", "--nth", "4"], 0, "16"),
            (
                ["reverse-add", "--seed", "196", "--nth", "129"],
                0,
                "8852285932234405389895643040879413465879935133421405821588",
            ),
            (["reverse-add", "--nth", "0", "--seed", "0"], 0, "0"),
            (["a367620", "--nth", "412987859"], 0, "19999999918"),
            (["a367620", "--nth", "412987860"], 0, "19999999999"),
            (["a367620", "--nth", "412987861"], 0, "20000000091"),
            (["collatz", "--nth", "4", "--seed", "27"], 0, "62"),
            (
                [
                    "collatz",
                    "--events",
                    "5",
                    "--seed",
                    "27",
                    "--info",
                    "safety.execution",
                ],
                0,
                "",
            ),
            (["collatz", "--nth", "1000000", "--seed", "27"], 0, "4"),
            (
                [
                    "collatz",
                    "--nth",
                    "999999",
                    "--seed",
                    "27",
                    "--max-output-bits",
                    "1",
                ],
                0,
                "1",
            ),
            (
                [
                    "collatz",
                    "--nth",
                    "1000000",
                    "--seed",
                    "27",
                    "--max-output-bits",
                    "2",
                ],
                2,
                "",
            ),
            (["fermat", "--nth", "0"], 0, "3"),
            (["mersenne", "--nth", "1"], 0, "1"),
            (
                [
                    "antihydra",
                    "--nth",
                    "10",
                    "--info",
                    "safety.ledger",
                    "--info",
                    "temporal.clock",
                    "--info",
                    "arithmetic.hensel",
                    "--info",
                    "arithmetic.mahler",
                    "--info",
                    "metrics",
                ],
                0,
                "454",
            ),
            (
                [
                    "fermat",
                    "--nth",
                    "4",
                    "--no-value",
                    "--info",
                    "number-theory.primality",
                    "--format",
                    "json",
                ],
                0,
                None,
            ),
            (
                [
                    "fermat",
                    "--nth",
                    "4",
                    "--no-value",
                    "--info",
                    "number-theory.primality",
                    "--max-candidate-bits",
                    "16",
                ],
                2,
                "",
            ),
            (["not-a-family", "--nth", "0"], 2, ""),
        ]
        commands.extend(
            (["a367620", "--nth", str(index)], 0, str(value))
            for index, value in comma_installed_reference_cases(repository_root())
        )
        for family, index, steps, source_options in (
            ("reverse-add", 79, 2, ("--seed", "196")),
            ("2rev10", 32, 10, ("--seed", "196")),
            ("collatz", 2, 2, ("--seed", "11")),
            ("antihydra", 16, 4, ()),
            ("fermat", 2, 3, ()),
            ("mersenne", 31, 16, ()),
        ):
            commands.append(
                (
                    [
                        family,
                        *source_options,
                        "--nth",
                        str(index),
                        "--no-value",
                        "--info",
                        "temporal.matrix",
                        "--temporal-matrix-steps",
                        str(steps),
                    ],
                    0,
                    "",
                )
            )
        cold_processes: list[dict[str, object]] = []
        _report_stage(f"cold-cli:start cases={len(commands)}")
        for index, (arguments, status, value) in enumerate(commands, start=1):
            _report_stage(
                f"cold-cli:case={index}/{len(commands)} command={arguments!r}"
            )
            started = perf_counter()
            observed = subprocess.run(
                [str(python), "-I", "-m", "number_compiler", *arguments],
                cwd=work,
                env=environment,
                capture_output=True,
                text=True,
                check=False,
            )
            cold_processes.append(
                {
                    "arguments": arguments,
                    "seconds": perf_counter() - started,
                    "exit_code": observed.returncode,
                    "stdout_bytes": len(observed.stdout.encode()),
                    "stderr_bytes": len(observed.stderr.encode()),
                }
            )
            if observed.returncode != status or (
                value is not None and observed.stdout.strip() != value
            ):
                raise ValueError(
                    f"installed CLI contract failed: {arguments}: {observed}"
                )
            if value is None:
                _verify_fermat_four_cli(observed.stdout)
            if "temporal.matrix" in arguments:
                matrix = json.loads(observed.stderr)["temporal.matrix"]
                ticks = int(arguments[arguments.index("--temporal-matrix-steps") + 1])
                capability = family_spec(family_id(arguments[0])).matrix
                assert capability is not None
                if (
                    matrix["status"] != "available"
                    or matrix["matrix_kind"] != "source-transfer"
                    or matrix["horizon"]
                    != {"ticks": ticks, "unit": capability.clock.value}
                    or matrix["execution_authority"] is not False
                ):
                    raise ValueError(
                        "installed matrix consumer lost its request contract"
                    )
            if arguments[0] == "2rev10" and "spatial.stencil" in arguments:
                details = json.loads(observed.stderr)
                endpoint = details["temporal.closed-form"]["views"]["endpoint"]["value"]
                rows = {
                    row["observer"]: row
                    for row in details["temporal.bank"]["envelopes"]
                }
                if (
                    details["spatial.stencil"]["digit"] != 8
                    or rows["growth"]["exact_sum"] != 24
                    or endpoint["prefix_steps"] != 16
                    or endpoint["entry_value"] != 173488
                    or endpoint["suffix_steps"] != 48
                    or details["spatial.pair-bank"]["position_unit"]
                    != "final_outer_to_inner_pair"
                ):
                    raise ValueError(
                        "installed 2rev10 cylinder observations are inexact"
                    )
            if arguments[0] == "prime" and "--info" in arguments:
                metrics = json.loads(observed.stderr)["metrics"]
                if (
                    metrics["prime_dag_states"] <= 0
                    or metrics["prime_discovery_queries"] <= 0
                    or metrics["prime_parent_gap_positions_materialized"] != 0
                ):
                    raise ValueError(
                        "installed prime CLI bypassed the descriptor owner"
                    )
            if arguments[0] == "antihydra" and "safety.ledger" in arguments:
                details = json.loads(observed.stderr)
                if details["safety.ledger"]["value"]["ledger"] != 11:
                    raise ValueError(
                        "installed Antihydra ledger differs from arithmetic source"
                    )
                mahler = details["arithmetic.mahler"]["value"]
                hensel = details["arithmetic.hensel"]["value"]
                execution = details["metrics"]["execution_metrics"]
                construction = execution["construction"]
                observations = execution["observations"]
                if (
                    "associated_action" in hensel
                    or mahler["associated_action"]["extent"] != 10
                    or mahler["associated_action"]["first_failure"] != 2
                    or construction["source_image_adapter_registrations"] != 1
                    or construction["arithmetic_result_publications"] != 1
                    or observations["mahler_source_composed_image_reads"] != 1
                    or observations["mahler_associated_action_demands"] != 1
                    or execution["projection"]["publications"] != 1
                ):
                    raise ValueError(
                        "installed Mahler consumer bypassed the shared scheduler"
                    )
            if arguments[0] == "collatz" and "safety.execution" in arguments:
                safety = json.loads(observed.stderr)["safety.execution"]
                if (
                    safety["value"]["events"] != 5
                    or safety["value"]["descended_below_source"]
                    or safety["value"]["all_time_claim"]
                ):
                    raise ValueError(
                        "installed safety consumer lost its admitted prefix"
                    )
            if (
                arguments[0] == "not-a-family"
                and "invalid choice" not in observed.stderr
            ):
                raise ValueError(
                    "unknown family did not produce an ordinary parser error"
                )
        _report_stage("cold-cli:complete")
        return {
            "wheel": wheel.name,
            "kernel_resources": [required_cycle_asset, required_fermat_anchor],
            "smoke": json.loads(smoke.stdout),
            "cli_value": "2",
            "cli_m11_factor": 23,
            "family_first_contract_cases": len(commands),
            "cold_process_samples": cold_processes,
        }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    parser.add_argument("--python-executable", type=Path)
    args = parser.parse_args()
    print(
        json.dumps(
            verify_wheel(
                args.wheel,
                python_executable=args.python_executable,
                extensions=requested_extensions(),
            ),
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

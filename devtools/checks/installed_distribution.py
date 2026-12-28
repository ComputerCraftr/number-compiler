"""Validate a built wheel in an isolated environment outside the source checkout."""

from __future__ import annotations

import argparse
import json
import os
import stat
import subprocess
import sys
import sysconfig
import tempfile
import zipfile
from collections import Counter
from collections.abc import Mapping
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from time import perf_counter

from devtools.checks.fermat_source_exports import (
    fermat_four_native_export,
    fermat_tripling_native_export,
)
from devtools.checks.installed_environment import installed_environment
from devtools.checks.package_contracts import DEVELOPER_ROOTS
from devtools.checks.test_run_evidence import file_sha256
from number_compiler.api.family_registry import family_spec
from number_compiler.arithmetic.contracts.family_identity import family_id
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from number_compiler.kernels._native_build import (
    EXTENSION_FLAGS,
    NATIVE_HEADER_SUFFIXES,
    NATIVE_SOURCE_SUFFIXES,
)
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


SOURCE_CYCLE_RELEASE_ASSET = "comma_source_cycle_v4.json"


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
        or primality.get("theorem_report_version") != 3
        or "etale_ring_multiplications" in primality
        or "etale_ring_multiplications_scope" in primality
        or certificate.get("family") != "fermat"
        or certificate.get("parameter") != 4
        or certificate.get("modulus_bits") != 17
        or certificate.get("method") != FERMAT_FOUR_SIGNED_ROTATION_METHOD
        or certificate.get("construction_raw_squarings") != 0
        or certificate.get("specialization_raw_squarings") != 0
        or certificate.get("certificate_report_version") != 3
        or certificate.get("carrier_enumeration") != "not-performed"
        or "carrier_states_enumerated" in certificate
        or "construction_states" in certificate
        or certificate.get("scalable_construction") is not True
    ):
        raise ValueError(
            "installed F4 primality did not use the checked signed rotation"
        )


def _report_stage(stage: str) -> None:
    """Keep the active wheel-verification phase visible to the run guard."""
    print(f"package-stage: {stage}", file=sys.stderr, flush=True)


def wheel_package_bytes(wheel: Path) -> dict[str, bytes]:
    """Read only canonical package paths for checking an installed wheel."""
    if wheel.suffix != ".whl":
        raise ValueError("expected a wheel")
    with zipfile.ZipFile(wheel) as archive:
        result: dict[str, bytes] = {}
        for name in archive.namelist():
            if not name.startswith("number_compiler/") or name.endswith("/"):
                continue
            member = Path(name)
            if name in result or ".." in member.parts or member.as_posix() != name:
                raise ValueError("invalid or duplicate wheel package member")
            result[name] = archive.read(name)
        if not result:
            raise ValueError("empty wheel package")
        return result


def validate_wheel_contents(
    wheel: Path,
    source: Path,
    *,
    extensions: tuple[str, ...] = (),
    extension_suffix: str | None = None,
) -> list[str]:
    """Reject stale build products and missing or changed package resources."""
    suffix = (
        extension_suffix
        if extension_suffix is not None
        else sysconfig.get_config_var("EXT_SUFFIX")
    )
    if extension_suffix is not None and (
        not extension_suffix.startswith(".")
        or not extension_suffix.endswith(".so")
        or "/" in extension_suffix
        or "\\" in extension_suffix
        or ".." in extension_suffix
    ):
        raise ValueError("invalid explicit extension suffix")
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
            "native_comma",
            "native_prime",
            "native_common",
            "native_power_quotient",
        )
    }
    native_suffixes = NATIVE_SOURCE_SUFFIXES | NATIVE_HEADER_SUFFIXES
    expected = {
        path.relative_to(source).as_posix(): path
        for path in (source / "number_compiler").rglob("*")
        if path.is_file()
        and "__pycache__" not in path.parts
        and path.name != ".DS_Store"
        and not path.name.startswith("._")
        and path.suffix not in (".so", ".pyd")
        and not (path.parent in native_sources and path.suffix in native_suffixes)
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


def verify_wheel_proof_payloads(
    wheel: Path | bytes, expected: Mapping[str, str]
) -> None:
    """Match the tested archive's proof payloads to checked export digests."""
    if not expected:
        raise ValueError("wheel proof verification requires checked exports")
    try:
        with zipfile.ZipFile(
            BytesIO(wheel) if isinstance(wheel, bytes) else wheel
        ) as archive:
            members = Counter(archive.namelist())
            for package_path, digest in expected.items():
                member = f"number_compiler/{package_path}"
                if members[member] != 1:
                    raise ValueError(f"tested wheel requires exactly one {member}")
                if sha256(archive.read(member)).hexdigest() != digest:
                    raise ValueError(
                        f"tested wheel proof bytes differ from the checked export: {member}"
                    )
    except zipfile.BadZipFile as error:
        raise ValueError("tested wheel archive is invalid") from error


def wheel_file_identity(wheel: Path) -> tuple[int, int, int]:
    """Return the filesystem identity of the actual tested archive."""
    info = wheel.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"tested wheel is not a regular file: {wheel.name}")
    return info.st_dev, info.st_ino, info.st_ctime_ns


def reject_generated_bytecode(venv: Path) -> None:
    """Refuse generated caches in a fresh portable wheel environment."""
    if venv.is_symlink() or not venv.is_dir():
        raise ValueError("invalid installed wheel environment")

    def fail(error: OSError) -> None:
        raise error

    for _base, _directories, files in os.walk(venv, followlinks=False, onerror=fail):
        if any(name.endswith(".pyc") for name in files):
            raise ValueError("installed wheel environment generated bytecode")


def verify_wheel(
    wheel: Path,
    *,
    python_executable: Path | None = None,
    extensions: tuple[str, ...] = (),
    source_cycle_native_export: Path | None = None,
    retained_installation: Path | None = None,
) -> dict[str, object]:
    """Check package contents, resource admission, public imports, and the CLI.

    When a native export directory is provided, also bind its exact bytes.
    """
    wheel = wheel.resolve(strict=True)
    wheel_sha256 = file_sha256(wheel)
    wheel_identity = wheel_file_identity(wheel)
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
    from number_compiler.sequences.comma.crt_prepared_index import PREPARED_ASSET
    from number_compiler.sequences.comma.source_cycle_index import INDEX_ASSET
    from number_compiler.sequences.comma.source_entry_receipt import SOURCE_ENTRY_ASSET

    required_cycle_asset = f"number_compiler/kernels/{SOURCE_CYCLE_RELEASE_ASSET}"
    required_comma_assets = {
        required_cycle_asset,
        f"number_compiler/{INDEX_ASSET}",
        f"number_compiler/{PREPARED_ASSET}",
        f"number_compiler/{SOURCE_ENTRY_ASSET}",
    }
    if not required_comma_assets <= set(members):
        raise ValueError(
            "installed distribution lacks the admitted source-cycle artifact"
        )
    required_fermat_assets = {
        f"number_compiler/{receipt.package_path}"
        for receipt in (fermat_four_native_export(), fermat_tripling_native_export())
    }
    if not required_fermat_assets <= set(members):
        raise ValueError("installed distribution lacks a Fermat source receipt")
    from number_compiler.sequences.power_numbers.mersenne_character import (
        ASSET as mersenne_asset,
    )

    required_mersenne_certificate = f"number_compiler/{mersenne_asset}"
    if required_mersenne_certificate not in members:
        raise ValueError("installed distribution lacks the M11 character certificate")
    from devtools.checks.antihydra_arithmetic_export import ASSET as antihydra_asset
    from number_compiler.sequences.antihydra.physical_certificate import (
        PHYSICAL_RESULT_ASSET,
    )

    if not {
        f"number_compiler/{antihydra_asset}",
        f"number_compiler/{PHYSICAL_RESULT_ASSET}",
    } <= set(members):
        raise ValueError("installed distribution lacks an Antihydra release contract")
    environment = installed_environment()
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    if retained_installation is not None:
        retained_installation.mkdir(mode=0o700)
    with (
        tempfile.TemporaryDirectory(prefix="number-compiler-cli-cache-") as cache,
        (
            nullcontext(str(retained_installation))
            if retained_installation is not None
            else tempfile.TemporaryDirectory(prefix="number-compiler-wheel-check-")
        ) as directory,
    ):
        work = Path(directory)
        venv = work / "environment"
        # Fresh interpreters may share compiled imports during this smoke only.
        # The installed runtime stays immutable for subsequent shard verification.
        isolated = ("-I", "-B", "-X", f"pycache_prefix={cache}")
        environment["PYTHONPYCACHEPREFIX"] = cache
        _report_stage("venv-create:start")
        subprocess.run(
            [
                str(python_executable or sys.executable),
                "-B",
                "-m",
                "venv",
                "--without-pip",
                str(venv),
            ],
            check=True,
            env=environment,
            capture_output=True,
            text=True,
        )
        reject_generated_bytecode(venv)
        _report_stage("venv-create:complete")
        python = venv / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
        _report_stage("wheel-install:start")
        subprocess.run(
            [
                str(python_executable or sys.executable),
                "-B",
                "-m",
                "pip",
                "--python",
                str(python),
                "install",
                "--no-compile",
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
        reject_generated_bytecode(venv)
        _report_stage("wheel-install:complete")
        # -B prevents implicit cache writes, even with a private prefix.
        # Compile once in disposable scratch for the fresh-process checks.
        (package,) = venv.glob("**/site-packages/number_compiler")
        if not package.resolve(strict=True).is_relative_to(venv.resolve(strict=True)):
            raise ValueError("installed package outside staging")
        subprocess.run(
            [str(python), *isolated, "-m", "compileall", "-q", "-j", "1", str(package)],
            cwd=work,
            env=environment,
            check=True,
            capture_output=True,
            text=True,
        )
        reject_generated_bytecode(venv)
        if not any(Path(cache).rglob("*.pyc")):
            raise ValueError("missing private verification cache")
        _report_stage("private-import-cache:complete")
        subprocess.run(
            [
                str(python),
                *isolated,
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
                    *isolated,
                    str(
                        repository_root()
                        / "tests/validation/runtime/installed_extensions_fixture.py"
                    ),
                    *extensions,
                ],
                cwd=work,
                env=environment,
                check=True,
                capture_output=True,
                text=True,
            )
        _report_stage("installed-oeis:start")
        from devtools.checks.installed_oeis import (
            oeis_installed_reference_cases,
            verify_installed_oeis,
        )

        oeis_cases = oeis_installed_reference_cases(
            comma_installed_reference_cases(repository_root())
        )
        verify_installed_oeis(
            python,
            isolated,
            venv,
            work,
            environment,
            oeis_cases,
        )
        _report_stage("installed-oeis:complete")
        _report_stage("installed-smoke:start")
        smoke = subprocess.run(
            [
                str(python),
                *isolated,
                str(
                    repository_root()
                    / "tests/validation/runtime/installed_distribution_smoke_fixture.py"
                ),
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
        fixture_arguments = [str(python), *isolated, str(fixture)]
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
        for contract in ("arithmetic", "physical"):
            _report_stage(f"installed-antihydra-{contract}:start")
            antihydra_fixture = (
                repository_root()
                / "tests/validation/antihydra"
                / f"antihydra_{contract}_installed_fixture.py"
            )
            subprocess.run(
                [str(python), *isolated, str(antihydra_fixture)],
                input=json.dumps(oeis_cases["A386792"])
                if contract == "arithmetic"
                else None,
                cwd=work,
                env=environment,
                check=True,
                capture_output=True,
                text=True,
            )
            _report_stage(f"installed-antihydra-{contract}:complete")
        _report_stage("installed-cli-contracts:start prime")
        cli = subprocess.run(
            [
                str(python),
                *isolated,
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
                *isolated,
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
            (
                [
                    "reverse-add",
                    "--seed",
                    "9" * 40 + "1" * 80 + "7" * 40,
                    "--first-palindrome-within",
                    "20",
                ],
                0,
                "none",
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

        def cold_process(
            arguments: list[str],
        ) -> tuple[subprocess.CompletedProcess[str], float]:
            started = perf_counter()
            observed = subprocess.run(
                [str(python), *isolated, "-m", "number_compiler", *arguments],
                cwd=work,
                env=environment,
                capture_output=True,
                text=True,
                check=False,
            )
            return observed, perf_counter() - started

        # Bound both concurrency and outstanding checks. Retain fixture order,
        # fresh interpreters and the enclosing process group's single deadline.
        with ThreadPoolExecutor(max_workers=3) as pool:
            for offset in range(0, len(commands), 3):
                batch = commands[offset : offset + 3]
                _report_stage(
                    f"cold-cli:batch={offset + 1}..{offset + len(batch)}/{len(commands)}"
                )
                pending = [pool.submit(cold_process, args) for args, _, _ in batch]
                for (arguments, status, value), future in zip(
                    batch, pending, strict=True
                ):
                    observed, seconds = future.result()
                    cold_processes.append(
                        {
                            "arguments": arguments,
                            "seconds": seconds,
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
                        ticks = int(
                            arguments[arguments.index("--temporal-matrix-steps") + 1]
                        )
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
                        endpoint = details["temporal.closed-form"]["views"]["endpoint"][
                            "value"
                        ]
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
        reject_generated_bytecode(venv)
        if (
            wheel_file_identity(wheel) != wheel_identity
            or file_sha256(wheel) != wheel_sha256
        ):
            raise ValueError("wheel changed during installed verification")
        return {
            "wheel": wheel.name,
            "wheel_sha256": wheel_sha256,
            **(
                {
                    "installed_python": str(python),
                    "wheel_file_identity": list(wheel_identity),
                }
                if retained_installation is not None
                else {}
            ),
            "kernel_resources": [
                required_cycle_asset,
                *sorted(required_fermat_assets),
                required_mersenne_certificate,
            ],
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

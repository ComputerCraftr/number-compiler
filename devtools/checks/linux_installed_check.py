"""Run the required installed-wheel checks inside the fenced Linux guest."""

from __future__ import annotations

import argparse
import json
import os
import runpy
import subprocess
import tempfile
from pathlib import Path
from typing import Literal, cast

from verified_tooling.process import python_process as process

Mode = Literal["native", "pure"]
_SCOPES = ("compressed", "clock", "value", "seed20")
_RAIL_CASES = ((196, 3005, 150), (196, 3016, 1354), (89, 3006, 150), (89, 3017, 1354))


_MAX_CAPTURE_BYTES = 64 * 1024**2


def run_guest_check(
    arguments: list[str],
    *,
    cwd: Path,
    environment: dict[str, str],
    payload: str | None = None,
    capture: bool = False,
) -> str:
    if not capture:
        process.run(
            arguments, cwd=cwd, env=environment, input=payload, text=True, check=True
        )
        return ""
    # Comparisons need their output, but must never buffer an unbounded child.
    with tempfile.TemporaryFile(mode="w+b") as stdin:
        if payload is not None:
            stdin.write(payload.encode("utf-8"))
            stdin.seek(0)
        with process.Popen(
            arguments, cwd=cwd, env=environment, stdin=stdin, stdout=subprocess.PIPE
        ) as child:
            assert child.stdout is not None
            result = bytearray()
            while True:
                chunk = child.stdout.read(65536)
                if not chunk:
                    break
                if len(result) + len(chunk) > _MAX_CAPTURE_BYTES:
                    child.kill()
                    child.wait()
                    raise ValueError("installed check output exceeds capture budget")
                result.extend(chunk)
            status = child.wait()
            if status:
                raise subprocess.CalledProcessError(status, arguments)
    return result.decode("utf-8")


def run_installed_checks(
    bin_dir: Path, fixtures: Path, mode: Mode, output: Path
) -> None:
    """Run the pinned fixture inventory using only the selected installation."""
    if mode not in ("native", "pure"):
        raise ValueError("wheel mode must be native or pure")
    runtime, reversal = fixtures / "runtime", fixtures / "reversal"
    required = (
        runtime / "comma_decimal_source_cases.py",
        runtime / "comma_powered_clock_installed_fixture.py",
        runtime / "collatz_tile_installed_fixture.py",
        reversal / "installed_exact_seeds_fixture.py",
    )
    if not _SCOPES or any(path.is_symlink() or not path.is_file() for path in required):
        raise ValueError("required installed fixture inventory is empty or unsafe")
    if (
        not output.is_dir()
        or not (bin_dir / "python").exists()
        or not (bin_dir / "number-compiler").is_file()
    ):
        raise ValueError("installed interpreter, CLI or output directory is missing")
    first = runpy.run_path(str(required[0])).get("N")
    if type(first) is not int or first <= 0:
        raise ValueError("first-wrap fixture must issue a positive integer N")
    environment = process.python_env(os.environ)
    environment.pop("PYTHONPATH", None)
    interpreter = str(bin_dir / "python")
    cli = str(bin_dir / "number-compiler")
    comma_env = {
        **environment,
        "NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX": "1",
        "NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "1",
        "NUMBER_COMPILER_ENABLE_COMMA_WEIGHTED_ARC": "1",
    }
    for scope in _SCOPES:
        payload = json.dumps(
            {"mode": mode, "first_wrap_index": str(first), "scope": scope}
        )
        text = run_guest_check(
            process.python_argv("isolated", str(required[1]), executable=interpreter),
            cwd=output,
            environment=comma_env,
            payload=payload,
            capture=True,
        )
        if not text.strip():
            raise ValueError("required comma fixture emitted no result")
        print(text, end="")
    for path, fixture_args in ((required[2], ()), (required[3], (mode,))):
        text = run_guest_check(
            process.python_argv(
                "isolated", str(path), *fixture_args, executable=interpreter
            ),
            cwd=output,
            environment=environment,
        )
    value = run_guest_check(
        [cli, "2rev10", "--seed", "1/7", "--nth", "2"],
        cwd=output,
        environment=environment,
        capture=True,
    )
    if value.strip() != "37/65":
        raise ValueError("installed rational CLI result changed")
    entry = run_guest_check(
        [
            cli,
            "comma",
            "--entry-cut",
            "1,7,900,-41",
            "--entry-band",
            "893,16",
            "--info",
            "metrics",
            "--format",
            "json",
        ],
        cwd=output,
        environment=environment,
        capture=True,
    )
    if not entry.strip():
        raise ValueError("installed Entry CLI emitted no result")
    (output / f"{mode}-entry.json").write_text(entry, encoding="utf-8")
    print(f"Passed {mode} Collatz, rational and Entry CLI checks")
    zero = reversal / "installed_zero_strip_owner_fixture.py"
    if zero.is_symlink():
        raise ValueError("optional zero-strip fixture is an alias")
    if zero.is_file():
        for factor in (2, 5):
            previous: str | None = None
            for enabled in ("0", "1"):
                env = {**environment, "NUMBER_COMPILER_ENABLE_ZERO_STRIP": enabled}
                packet = run_guest_check(
                    process.python_argv(
                        "isolated",
                        str(zero),
                        mode,
                        str(factor),
                        enabled,
                        executable=interpreter,
                    ),
                    cwd=output,
                    environment=env,
                    capture=True,
                )
                decoded: object = json.loads(packet)
                if type(decoded) is not dict:
                    raise ValueError("zero-strip fixture did not emit an object")
                data = cast(dict[str, object], decoded)
                expected = run_guest_check(
                    [cli, f"{factor}rev10", "--seed", "19673482", "--nth", "512"],
                    cwd=output,
                    environment=env,
                    capture=True,
                ).strip()
                if not expected or (mode == "native" and data.get("value") != expected):
                    raise ValueError("zero-strip installed output disagrees")
                if previous is not None and previous != expected:
                    raise ValueError("zero-strip flag changed the CLI result")
                (output / f"{mode}-{factor}-{enabled}.band").write_text(
                    expected + "\n", encoding="utf-8"
                )
                previous = expected
                print(packet, end="")
    staircase = reversal / "staircase_installed_fixture.py"
    if staircase.is_symlink():
        raise ValueError("optional staircase fixture is an alias")
    if staircase.is_file():
        run_guest_check(
            process.python_argv(
                "isolated", str(staircase), mode, executable=interpreter
            ),
            cwd=output,
            environment=environment,
        )
    rail = reversal / "installed_seed196_rail_fixture.py"
    if rail.is_symlink():
        raise ValueError("optional rail fixture is an alias")
    if rail.is_file():
        for seed, tick, position in _RAIL_CASES:
            args = [
                "2rev10",
                "--seed",
                str(seed),
                "--nth",
                str(tick),
                "--max-state-bits",
                "32768",
                "--no-value",
                "--info",
                "spatial.digit-band",
                "--spatial-band-start",
                str(position),
                "--spatial-band-count",
                "1",
                "--format",
                "json",
            ]
            hit = run_guest_check(
                process.python_argv(
                    "isolated", str(rail), *args, executable=interpreter
                ),
                cwd=output,
                environment={**environment, "NUMBER_COMPILER_ENABLE_SEED196_RAIL": "1"},
                capture=True,
            )
            exact = run_guest_check(
                [cli, *args],
                cwd=output,
                environment={**environment, "NUMBER_COMPILER_ENABLE_SEED196_RAIL": "0"},
                capture=True,
            )
            if hit != exact:
                raise ValueError("installed rail and exact results differ")
            print(
                f"{mode} Seed {seed} tick {tick} certified hit equals exact: {hit}",
                end="",
            )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin_dir", type=Path)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("mode", choices=("native", "pure"))
    parser.add_argument("--output", type=Path, default=Path.cwd())
    args = parser.parse_args()
    run_installed_checks(args.bin_dir, args.fixtures, args.mode, args.output)


if __name__ == "__main__":
    main()

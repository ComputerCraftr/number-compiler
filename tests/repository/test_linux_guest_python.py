"""Source-level controls for the offline Linux guest's required checks."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from devtools.checks import linux_installed_check as guest
from devtools.checks import linux_release_guest


def test_installed_checks_run_all_required_modes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    fixtures = tmp_path / "fixtures"
    runtime = fixtures / "runtime"
    reversal = fixtures / "reversal"
    runtime.mkdir(parents=True)
    reversal.mkdir()
    (runtime / "comma_decimal_source_cases.py").write_text("N = 42\n", encoding="utf-8")
    for path in (
        runtime / "comma_powered_clock_installed_fixture.py",
        runtime / "collatz_tile_installed_fixture.py",
        reversal / "installed_exact_seeds_fixture.py",
        reversal / "installed_zero_strip_owner_fixture.py",
        reversal / "staircase_installed_fixture.py",
        reversal / "installed_seed196_rail_fixture.py",
    ):
        path.touch()
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    (bin_dir / "python").touch()
    (bin_dir / "number-compiler").touch()
    calls: list[tuple[list[str], dict[str, str], str | None]] = []

    def run(
        arguments: list[str],
        *,
        cwd: Path,
        environment: dict[str, str],
        payload: str | None = None,
        capture: bool = False,
    ) -> str:
        assert cwd == tmp_path
        assert "PYTHONPATH" not in environment
        calls.append((arguments, environment, payload))
        if payload is not None:
            return '{"ok": true}\n'
        if any(
            arg.endswith("installed_zero_strip_owner_fixture.py") for arg in arguments
        ):
            return '{"value": "37/65"}'
        if "2rev10" in arguments and "--no-value" in arguments:
            return "ok\n"
        if "comma" in arguments:
            return '{"entry": true}\n'
        if "2rev10" in arguments or "5rev10" in arguments:
            return "37/65\n"
        return "ok\n"

    monkeypatch.setattr(guest, "run_guest_check", run)
    for mode in ("native", "pure"):
        guest.run_installed_checks(bin_dir, fixtures, mode, tmp_path)
        payloads = [json.loads(item[2]) for item in calls if item[2] is not None]
        assert [item["scope"] for item in payloads[-4:]] == list(guest._SCOPES)
        assert all(
            item["first_wrap_index"] == "42" and item["mode"] == mode
            for item in payloads[-4:]
        )
        assert (tmp_path / f"{mode}-entry.json").read_text(
            encoding="utf-8"
        ) == '{"entry": true}\n'
    rail = reversal / "installed_seed196_rail_fixture.py"
    rail.unlink()
    with pytest.raises(ValueError, match="required installed fixture"):
        guest.run_installed_checks(bin_dir, fixtures, "pure", tmp_path)
    rail.touch()
    (runtime / "comma_decimal_source_cases.py").write_text(
        "N = False\n", encoding="utf-8"
    )
    with pytest.raises(ValueError, match="positive integer"):
        guest.run_installed_checks(bin_dir, fixtures, "native", tmp_path)


def test_checked_source_rejects_bad_revision_before_git(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="full Git revision"):
        linux_release_guest._checked_source(tmp_path, "not-a-revision")


def test_missing_fixture_fails_before_execution(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def fail(*_args: object, **_kwargs: object) -> str:
        raise AssertionError("fixture execution must not start")

    monkeypatch.setattr(guest, "run_guest_check", fail)
    with pytest.raises(ValueError, match="required installed fixture"):
        guest.run_installed_checks(tmp_path, tmp_path, "native", tmp_path)


def test_child_output_is_bounded_and_failures_propagate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import os
    import subprocess
    import sys

    monkeypatch.setattr(guest, "_MAX_CAPTURE_BYTES", 16)
    with pytest.raises(ValueError, match="capture budget"):
        guest.run_guest_check(
            [sys.executable, "-c", "print('x' * 100)"],
            cwd=tmp_path,
            environment=dict(os.environ),
            capture=True,
        )
    with pytest.raises(subprocess.CalledProcessError):
        guest.run_guest_check(
            [sys.executable, "-c", "raise SystemExit(7)"],
            cwd=tmp_path,
            environment=dict(os.environ),
            capture=True,
        )
    with pytest.raises(subprocess.CalledProcessError):
        guest.run_guest_check(
            [sys.executable, "-c", "raise SystemExit(9)"],
            cwd=tmp_path,
            environment=dict(os.environ),
        )


def test_venv_bytecode_audit(tmp_path: Path) -> None:
    linux_release_guest._check_no_bytecode(tmp_path)
    (tmp_path / "generated.pyc").write_bytes(b"invalid bytecode")
    with pytest.raises(ValueError, match="bytecode"):
        linux_release_guest._check_no_bytecode(tmp_path)


def test_targeted_install_does_not_compile(tmp_path: Path) -> None:
    import os
    import subprocess
    import sys
    import zipfile

    venv = tmp_path / "venv"
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PIP_CONFIG_FILE": os.devnull}
    subprocess.run(
        [sys.executable, "-B", "-m", "venv", "--without-pip", str(venv)],
        env=env,
        check=True,
    )
    linux_release_guest._check_no_bytecode(venv)
    wheel = tmp_path / "sample_guest_test-1.0-py3-none-any.whl"
    with zipfile.ZipFile(wheel, "w") as archive:
        archive.writestr("sample_guest_test.py", "value = 7\n")
        archive.writestr(
            "sample_guest_test-1.0.dist-info/METADATA",
            "Metadata-Version: 2.1\nName: sample-guest-test\nVersion: 1.0\n",
        )
        archive.writestr(
            "sample_guest_test-1.0.dist-info/WHEEL",
            "Wheel-Version: 1.0\nGenerator: test\nRoot-Is-Purelib: true\nTag: py3-none-any\n",
        )
        archive.writestr(
            "sample_guest_test-1.0.dist-info/RECORD",
            "sample_guest_test.py,,\nsample_guest_test-1.0.dist-info/METADATA,,\nsample_guest_test-1.0.dist-info/WHEEL,,\nsample_guest_test-1.0.dist-info/RECORD,,\n",
        )
    target = str(venv / "bin/python")
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "pip",
            "--python",
            target,
            "install",
            "--no-index",
            "--no-deps",
            "--no-compile",
            str(wheel),
        ],
        env=env,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    linux_release_guest._check_no_bytecode(venv)
    subprocess.run(
        [
            target,
            "-B",
            "-c",
            "import sample_guest_test; assert sample_guest_test.value == 7",
        ],
        env=env,
        check=True,
    )
    linux_release_guest._check_no_bytecode(venv)

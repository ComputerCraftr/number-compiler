"""Failed disposable builds require their source, receipts and exact contents."""

import base64
import csv
import hashlib
import json
import os
import subprocess
import sys
import venv
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest

from devtools.maintenance import failed_build_retirement as failed
from devtools.maintenance import failed_build_retirement_common as common
from devtools.maintenance import installed_payload_retirement as owner
from tests.repository.test_installed_payload_retirement import (
    historical_install as historical_install,
)


def _record(site: Path, dist: Path, members: list[Path]) -> None:
    path = dist / "RECORD"
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        for item in members:
            content = item.read_bytes()
            digest = (
                base64.urlsafe_b64encode(hashlib.sha256(content).digest())
                .rstrip(b"=")
                .decode()
            )
            writer.writerow(
                (os.path.relpath(item, site), "sha256=" + digest, str(len(content)))
            )
        writer.writerow((os.path.relpath(path, site), "", ""))


def _installed(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> tuple[Path, Path, Path, Path, Path]:
    root, package, old_wheel = historical_install
    env = package.parents[3]
    site = package.parent
    wheel = old_wheel.with_name("number_compiler-0.1-py3-none-any.whl")
    old_wheel.rename(wheel)
    verification = wheel.parent / "verification.json"
    data = json.loads(verification.read_text())
    data["wheel"] = wheel.name
    verification.write_text(json.dumps(data))
    run = next((root / "results/runs").iterdir())
    manifest = run / "manifest.json"
    manifest_data = json.loads(manifest.read_text())
    manifest_data["tool_versions"]["python"] = sys.version.split()[0]
    manifest.write_text(json.dumps(manifest_data))
    (env / "include").mkdir()
    (env / ".gitignore").write_bytes(
        b"# Created by venv; see https://docs.python.org/3/library/venv.html\n*\n"
    )
    interpreter = Path(sys.executable).resolve()
    (env / "bin" / "python3").symlink_to(
        f"python{sys.version_info.major}.{sys.version_info.minor}"
    )
    (
        env / "bin" / f"python{sys.version_info.major}.{sys.version_info.minor}"
    ).symlink_to(interpreter)
    scripts = Path(venv.__file__).parent / "scripts"
    for group, names in (
        ("common", ("activate", "Activate.ps1", "activate.fish")),
        ("posix", ("activate.csh",)),
    ):
        for name in names:
            source = scripts / group / name
            context = SimpleNamespace(
                env_dir=str(env),
                env_name=env.name,
                prompt=env.name,
                bin_name="bin",
                env_exe=str(env / "bin/python"),
                script_path=str(source),
            )
            text = venv.EnvBuilder().replace_variables(
                source.read_bytes().decode("utf-8"), context
            )
            (env / "bin" / name).write_bytes(text.encode())
    for name, version in (("pip", "1.0"), ("number_compiler", "0.1")):
        dist = site / f"{name}-{version}.dist-info"
        dist.mkdir()
        (dist / "METADATA").write_text(f"Name: {name}\nVersion: {version}\n")
        (dist / "INSTALLER").write_bytes(b"pip\n")
        if name == "pip":
            package_dir = site / "pip"
            package_dir.mkdir()
            (package_dir / "__init__.py").write_text("value = 1\n")
            payload = package_dir / "__init__.py"
        else:
            payload = package / "__init__.py"
        _record(site, dist, [dist / "METADATA", dist / "INSTALLER", payload])
    (site / ".DS_Store").write_bytes(b"\x00\x00\x00\x01Bud1" + b"\x00" * 32)
    package_review = tmp_path / "package-review.json"
    package_completion = tmp_path / "package-completion.json"
    owner.plan(root, package, package_review)
    owner.apply(root, package_review, package_completion)
    return root, env, wheel, package_review, package_completion


def test_failed_environment_then_wheel_retirement(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    review, done = tmp_path / "env-review.json", tmp_path / "env-complete.json"
    result = failed.plan(
        root, env, review, prior_review=prior, prior_completion=completed
    )
    assert result["valid_acceptance"] is False
    assert result["installed_versions"] == {"pip": "1.0", "number-compiler": "0.1"}
    count, size, allocated = (
        result["payload_count"],
        result["payload_bytes"],
        result["allocated_bytes"],
    )
    assert type(count) is int and count > 10
    assert type(size) is int and size > 0
    assert type(allocated) is int and allocated > 0
    failed.apply(root, review, done)
    assert not env.exists() and wheel.exists()
    wheel_review, wheel_done = (
        tmp_path / "wheel-review.json",
        tmp_path / "wheel-complete.json",
    )
    wheel_result = failed.plan(
        root, wheel, wheel_review, prior_review=review, prior_completion=done
    )
    assert (
        wheel_result["valid_acceptance"] is False and wheel_result["payload_count"] == 1
    )
    failed.apply(root, wheel_review, wheel_done)
    assert (
        not wheel.exists() and prior.exists() and completed.exists() and done.exists()
    )


@pytest.mark.parametrize(
    "mutation",
    ("unknown", "finder", "record", "hardlink", "active", "source", "missing_prior"),
)
def test_failed_environment_refuses_changed_or_live_content(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    mutation: str,
) -> None:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    site = next((env / "lib").iterdir()) / "site-packages"
    if mutation == "unknown":
        (site / "original.txt").write_text("keep")
    elif mutation == "finder":
        (site / ".DS_Store").write_bytes(b"not a Finder file")
    elif mutation == "record":
        (site / "pip" / "__init__.py").write_text("changed")
    elif mutation == "hardlink":
        os.link(env / "pyvenv.cfg", tmp_path / "config-alias")
    elif mutation == "active":

        def active(
            _scope: Path, *, held_directory: tuple[int, Path] | None = None
        ) -> tuple[str, ...]:
            return ("",)

        monkeypatch.setattr(owner, "inspect_paths_in_use", active)
    elif mutation == "source":
        manifest = next((root / "results/runs").iterdir()) / "manifest.json"
        manifest.write_bytes(manifest.read_bytes() + b" ")
    else:
        completed.unlink()
    with pytest.raises((ValueError, FileNotFoundError)):
        failed.plan(
            root,
            env,
            tmp_path / "refused.json",
            prior_review=prior,
            prior_completion=completed,
        )
    assert env.exists() and wheel.exists() and not (tmp_path / "refused.json").exists()


def _reviewed_environment(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> tuple[Path, Path, Path, Path]:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    review = tmp_path / "env-review.json"
    failed.plan(root, env, review, prior_review=prior, prior_completion=completed)
    return root, env, wheel, review


def test_failed_environment_change_after_review_refuses(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
) -> None:
    root, env, wheel, review = _reviewed_environment(historical_install, tmp_path)
    (env / "unknown-original").write_text("preserve")
    with pytest.raises(ValueError):
        failed.apply(root, review, tmp_path / "env-complete.json")
    assert (env / "unknown-original").read_text() == "preserve"
    assert wheel.exists() and not (tmp_path / "env-complete.json").exists()


def test_wheel_requires_completed_environment_retirement(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
) -> None:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    with pytest.raises(ValueError, match="prior environment retirement"):
        failed.plan(
            root,
            wheel,
            tmp_path / "wheel-review.json",
            prior_review=prior,
            prior_completion=completed,
        )
    assert env.exists() and wheel.exists()


def test_failed_environment_refuses_other_registered_worktree_alias(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    other = tmp_path / "other-worktree"
    other.mkdir()
    (other / "results").symlink_to(root / "results", target_is_directory=True)
    original = cast(Callable[..., bytes | str], subprocess.check_output)

    def worktrees(args: list[str], **kwargs: object) -> bytes | str:
        if args == ["git", "worktree", "list", "--porcelain", "-z"]:
            return (
                b"worktree "
                + os.fsencode(root)
                + b"\0\0worktree "
                + os.fsencode(other)
                + b"\0\0"
            )
        return original(args, **kwargs)

    monkeypatch.setattr(subprocess, "check_output", worktrees)

    def no_references(_path: Path) -> set[str]:
        return set()

    monkeypatch.setattr(common, "maintained_references", no_references)
    with pytest.raises(ValueError, match="worktree aliases"):
        failed.plan(
            root,
            env,
            tmp_path / "refused.json",
            prior_review=prior,
            prior_completion=completed,
        )
    assert env.exists() and wheel.exists()


def test_failed_environment_process_after_review_refuses(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, env, wheel, review = _reviewed_environment(historical_install, tmp_path)

    def active(
        _scope: Path, *, held_directory: tuple[int, Path] | None = None
    ) -> tuple[str, ...]:
        return ("",)

    monkeypatch.setattr(owner, "inspect_paths_in_use", active)
    with pytest.raises(ValueError, match="live process"):
        failed.apply(root, review, tmp_path / "env-complete.json")
    assert (
        env.exists()
        and wheel.exists()
        and not (tmp_path / "env-complete.json").exists()
    )


def test_failed_environment_uses_existing_retirement_cli(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    root, env, wheel, prior, completed = _installed(historical_install, tmp_path)
    receipt, completion = tmp_path / "env-review.json", tmp_path / "env-complete.json"
    monkeypatch.setattr(owner, "repository_root", lambda: root)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "retention",
            "--plan",
            str(env),
            "--prior-review",
            str(prior),
            "--prior-completion",
            str(completed),
            "--receipt",
            str(receipt),
        ],
    )
    assert owner.main() == 0
    assert (
        json.loads(capsys.readouterr().out)["kind"]
        == "historical-failed-environment-retirement"
    )
    monkeypatch.setattr(
        sys,
        "argv",
        ["retention", "--apply", str(receipt), "--completion", str(completion)],
    )
    assert owner.main() == 0
    assert json.loads(capsys.readouterr().out)["valid_acceptance"] is False
    assert not env.exists() and wheel.exists()

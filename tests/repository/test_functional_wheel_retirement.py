"""Check functional pure-wheel recovery binds its real build artifacts."""

import base64
import csv
import hashlib
import io
import json
import stat
import sys
import zipfile
from pathlib import Path
from typing import cast

import pytest

from devtools.maintenance import functional_wheel_retirement as functional
from devtools.maintenance import installed_payload_retirement as retirement
from tests.repository.test_installed_payload_retirement import (
    historical_install as historical_install,
)


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _write_wheel(
    path: Path, *, year: int = 2000, changed: str = "", bad_record: str = ""
) -> None:
    entries = {
        "number_compiler/__init__.py": b"value = 42\n",
        "number_compiler/kernels/comma.json": b'{"physical": true}\n',
        "fixture-0.1.dist-info/METADATA": b"Name: fixture\nVersion: 0.1\n",
    }
    if changed == "content":
        entries["number_compiler/__init__.py"] = b"value = 99\n"
    elif changed == "resource":
        entries["number_compiler/kernels/comma.json"] = b'{"physical": false}\n'
    elif changed == "metadata":
        entries["fixture-0.1.dist-info/METADATA"] = b"Name: fixture\nVersion: 0.2\n"
    record_name = "fixture-0.1.dist-info/RECORD"
    rows: list[list[str]] = []
    for name, data in entries.items():
        digest = (
            base64.urlsafe_b64encode(hashlib.sha256(data).digest())
            .rstrip(b"=")
            .decode()
        )
        rows.append([name, "sha256=" + digest, str(len(data))])
    rows.append([record_name, "", ""])
    if bad_record == "missing":
        rows.pop(0)
    elif bad_record == "duplicate":
        rows.append(rows[0])
    elif bad_record == "digest":
        rows[0][1] = "sha256=" + "A" * 43
    elif bad_record == "size":
        rows[0][2] = "999"
    elif bad_record == "self":
        rows[-1][1] = "sha256=" + "A" * 43
    elif bad_record == "extra":
        rows.append(["extra", "", ""])
    output = io.StringIO(newline="")
    csv.writer(output, lineterminator="\n").writerows(rows)
    entries[record_name] = output.getvalue().encode()
    with zipfile.ZipFile(path, "w") as archive:
        for name, data in entries.items():
            info = zipfile.ZipInfo(name, (year, 1, 1, 0, 0, 0))
            info.create_system = 3
            mode = (
                0o755
                if changed == "executable" and name.endswith("/__init__.py")
                else 0o644
            )
            info.external_attr = (stat.S_IFREG | mode) << 16
            archive.writestr(info, data)


def _recovery(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> tuple[Path, Path, Path, Path, Path, Path]:
    root, target, original = historical_install
    kernels = target / "kernels"
    kernels.mkdir()
    (kernels / "comma.json").write_bytes(b'{"physical": true}\n')
    _write_wheel(original)
    verification = original.parent / "verification.json"
    recorded = json.loads(verification.read_text())
    recorded["wheel_sha256"] = _sha(original)
    verification.write_text(json.dumps(recorded))
    prior = tmp_path / "installed-review.json"
    completed = tmp_path / "installed-completion.json"
    prior_data = retirement.plan(root, target, prior)
    retirement.apply(root, prior, completed)
    rebuilt = tmp_path / "rebuilt-py3-none-any.whl"
    _write_wheel(rebuilt, year=2001)
    assert _sha(original) != _sha(rebuilt)
    source = cast(dict[str, object], prior_data["source"])

    dependencies = {}
    artifacts = {}
    for name, version in (("pip", "3.2"), ("setuptools", "9.7")):
        artifact = tmp_path / f"{name}-{version}-py3-none-any.whl"
        with zipfile.ZipFile(artifact, "w") as archive:
            archive.writestr(
                f"{name}-{version}.dist-info/METADATA",
                f"Name: {name}\nVersion: {version}\n",
            )
            if name == "setuptools":
                archive.writestr(
                    "setuptools/_vendor/wheel-1.dist-info/METADATA",
                    "Name: wheel\nVersion: 1\n",
                )
        key = f"{name}-{version}"
        dependencies[key] = _sha(artifact)
        artifacts[key] = str(artifact)
    smoke = {"family": "3rev6", "index": 4, "value": "17"}
    smoke_path = tmp_path / "smoke.stdout"
    smoke_path.write_text(json.dumps(smoke) + "\n")
    python_path = Path(sys.executable).resolve()

    def command(args: list[str]) -> dict[str, object]:
        return {"argv": args, "result": 0, "stdout_sha256": "0" * 64}

    smoke_command = command(
        [
            "venv/bin/number-compiler",
            "3rev6",
            "--seed",
            "7",
            "--nth",
            "4",
            "--format",
            "json",
        ]
    )
    smoke_command["stdout_sha256"] = _sha(smoke_path)
    report = {
        "source": source["git_commit"],
        "tree": source["git_tree"],
        "original_sha256": _sha(original),
        "rebuilt_sha256": _sha(rebuilt),
        "python_sha256": _sha(python_path),
        "dependencies": dependencies,
        "dependency_artifacts": artifacts,
        "smoke": smoke,
        "smoke_stdout": str(smoke_path),
        "historical_manifest": _sha(
            root
            / "results"
            / str(prior_data["target"]).split("/package-pure/")[0]
            / "manifest.json"
        ),
        "retired": False,
        "acceptance": False,
        "members": 4,
        "differing_members": [],
        "byte_identical": False,
        "commands": [
            command([str(python_path), "-I", "-m", "venv", "venv"]),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "install",
                    "--no-index",
                    "--no-deps",
                    "pip-3.2-py3-none-any.whl",
                    "setuptools-9.7-py3-none-any.whl",
                ]
            ),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "wheel",
                    "--no-index",
                    "--no-deps",
                    "--no-build-isolation",
                    "-w",
                    "output",
                    "source",
                ]
            ),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "install",
                    "--no-index",
                    "--no-deps",
                    "output/fixture-py3-none-any.whl",
                ]
            ),
            smoke_command,
        ],
    }
    recovery = tmp_path / "rebuild.json"
    recovery.write_text(json.dumps(report))
    return root, original, rebuilt, recovery, prior, completed


def test_functional_wheel_plan_revalidates_rebuilt_before_retirement(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    receipt = tmp_path / "wheel-review.json"
    result = functional.plan(
        root,
        original,
        receipt,
        recovery=recovery,
        rebuilt=rebuilt,
        prior_review=prior,
        prior_completion=completed,
    )
    assert result["valid_acceptance"] is False
    assert result["exact_archive_equal"] is False
    assert result["member_count"] == 4
    report = json.loads(recovery.read_text())
    dependency = Path(report["dependency_artifacts"]["pip-3.2"])
    original_dependency = dependency.read_bytes()
    dependency.write_bytes(b"changed")
    with pytest.raises(ValueError, match="dependency artifact differs"):
        functional.apply(root, receipt, tmp_path / "dependency-refusal.json")
    assert original.is_file()
    dependency.write_bytes(original_dependency)
    smoke = Path(report["smoke_stdout"])
    original_smoke = smoke.read_bytes()
    smoke.write_bytes(b"changed")
    with pytest.raises(ValueError, match="smoke output digest differs"):
        functional.apply(root, receipt, tmp_path / "smoke-refusal.json")
    assert original.is_file()
    smoke.write_bytes(original_smoke)
    rebuilt.unlink()
    with pytest.raises(FileNotFoundError):
        functional.apply(root, receipt, tmp_path / "refused.json")
    assert original.is_file() and not (tmp_path / "refused.json").exists()


@pytest.mark.parametrize("changed", ("content", "resource", "metadata", "executable"))
def test_functional_wheel_requires_identical_members_and_bound_recipe(
    historical_install: tuple[Path, Path, Path], tmp_path: Path, changed: str
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    _write_wheel(rebuilt, year=2001, changed=changed)
    report["rebuilt_sha256"] = _sha(rebuilt)
    recovery.write_text(json.dumps(report))
    with pytest.raises(ValueError, match="member contents differ"):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_rejects_unsafe_duplicate_archive(tmp_path: Path) -> None:
    archive = tmp_path / "bad.whl"
    with zipfile.ZipFile(archive, "w") as wheel:
        wheel.writestr("../escape", "bad")
    with pytest.raises(ValueError, match="unsafe"):
        functional.wheel_members(archive)


def test_functional_wheel_retirement_keeps_verified_rebuild(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    receipt = tmp_path / "wheel-review.json"
    functional.plan(
        root,
        original,
        receipt,
        recovery=recovery,
        rebuilt=rebuilt,
        prior_review=prior,
        prior_completion=completed,
    )
    result = functional.apply(root, receipt, tmp_path / "wheel-completion.json")
    assert result["valid_acceptance"] is False
    assert result["exact_archive_equal"] is False
    assert not original.exists() and rebuilt.is_file() and recovery.is_file()


@pytest.mark.parametrize(
    "alteration",
    (
        "source",
        "recipe",
        "claimed_equality",
        "prior",
        "reusable",
        "digest_ref",
        "dependency_digest",
        "dependency_bytes",
        "dependency_identity",
        "smoke_bytes",
        "smoke_claim",
        "smoke_command",
    ),
)
def test_functional_wheel_refuses_unbound_provenance(
    historical_install: tuple[Path, Path, Path], tmp_path: Path, alteration: str
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    if alteration == "source":
        report["source"] = "0" * 40
    elif alteration == "recipe":
        report["commands"][2]["argv"].remove("--no-build-isolation")
    elif alteration == "claimed_equality":
        report["byte_identical"] = True
    elif alteration == "dependency_digest":
        report["dependencies"]["pip-3.2"] = "f" * 64
    elif alteration == "dependency_bytes":
        Path(report["dependency_artifacts"]["pip-3.2"]).write_bytes(b"changed")
    elif alteration == "dependency_identity":
        artifact = Path(report["dependency_artifacts"]["pip-3.2"])
        with zipfile.ZipFile(artifact, "w") as archive:
            archive.writestr("pip-3.2.dist-info/METADATA", "Name: pip\nVersion: 4.0\n")
        report["dependencies"]["pip-3.2"] = _sha(artifact)
    elif alteration == "smoke_command":
        report["commands"][-1]["argv"][1] = "2rev10"
    elif alteration == "smoke_bytes":
        Path(report["smoke_stdout"]).write_text("{}\n")
    elif alteration == "smoke_claim":
        report["smoke"]["value"] = "18"
    elif alteration == "prior":
        completed.chmod(0o600)
        completed.write_text(json.dumps({"target": "forged"}))
    elif alteration == "reusable":
        run = original.parents[3]
        (run / "still-reusable.json").write_text(json.dumps({"reusable": True}))
    else:
        (root / "results" / "other.json").write_text(json.dumps(_sha(original)))
    recovery.write_text(json.dumps(report))
    with pytest.raises(ValueError):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_refuses_live_run(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    relative = original.relative_to(root / "results")

    def active(
        _scope: Path, *, held_directory: tuple[int, Path] | None = None
    ) -> tuple[str, ...]:
        return (str(relative),)

    monkeypatch.setattr(retirement, "paths_in_use", active)
    with pytest.raises(ValueError, match="live process"):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_accepts_recorded_scalar_smoke(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    smoke = Path(report["smoke_stdout"])
    smoke.write_text("17\n")
    report["smoke"] = 17
    report["commands"][-1]["stdout_sha256"] = _sha(smoke)
    report["commands"][-1]["argv"] = [
        "venv/bin/number-compiler",
        "fermat",
        "--nth",
        "3",
    ]
    recovery.write_text(json.dumps(report))
    review = functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert review["valid_acceptance"] is False


@pytest.mark.parametrize(
    "bad_record", ("missing", "duplicate", "digest", "size", "self", "extra")
)
def test_functional_wheel_rejects_invalid_record(
    tmp_path: Path, bad_record: str
) -> None:
    wheel = tmp_path / "bad-record.whl"
    _write_wheel(wheel, bad_record=bad_record)
    with pytest.raises(ValueError, match="RECORD"):
        functional.wheel_members(wheel)

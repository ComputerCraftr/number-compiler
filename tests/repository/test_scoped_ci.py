"""NC's hosted and local source plan select the same guarded work."""

import subprocess
from pathlib import Path
from typing import cast
from unittest.mock import Mock

import pytest

from devtools.maintenance import scoped_ci
from verified_tooling.ci_plan.plan import Identity, Step, execute


def _git(root: Path, *args: str) -> str:
    return subprocess.check_output(("git", *args), cwd=root, text=True).strip()


def _repo(root: Path) -> tuple[str, str]:
    subprocess.run(("git", "init", "-q", str(root)), check=True)
    _git(root, "config", "user.name", "NC test")
    _git(root, "config", "user.email", "nc@example.invalid")
    (root / "old.py").write_text("x = 1\n")
    _git(root, "add", ".")
    _git(root, "commit", "-qm", "base")
    base = _git(root, "rev-parse", "HEAD")
    for name in (
        "devtools/ leading.py",
        "devtools/checks/pyright_policy.py",
        "docs/a.md",
        "src/a.py",
        "src/number_compiler/arithmetic/fields/backward_radix.py",
        "proofs/isabelle/A.thy",
    ):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("x\n")
    (root / "old.py").unlink()
    _git(root, "add", "-A")
    _git(root, "commit", "-qm", "tip")
    return base, _git(root, "rev-parse", "HEAD")


def _identity(root: Path) -> Identity:
    return Identity(
        revision="a" * 40,
        tree="b" * 40,
        links=(("tooling", "c" * 40),),
        platform="linux",
        os_version="test",
        arch="x86_64",
        target="test",
        tools=(("python", "test"), ("node", "v26.15.1:/node:" + "a" * 64)),
        profile="test",
        features=(),
        artifact="none",
        cap=1,
        cwd=str(root),
        environment_digest="d" * 64,
    )


def test_plan_matches_scoped_commands_and_refuses_failed_prerequisite(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.checks import pyright_policy

    monkeypatch.setattr(pyright_policy, "node_executable", lambda: Path("/node"))
    base, tip = _repo(tmp_path)
    steps = scoped_ci.plan(tmp_path, base, tip, tmp_path, _identity(tmp_path))
    assert [step.name for step in steps] == [
        "toolchain",
        "inventory",
        "format",
        "lint",
        "mypy",
        "pyright-0001",
        "docs",
        "proof-index",
        "unit",
    ]
    formatting = steps[2].argv
    inventory = steps[1].argv
    assert "--show-files" in inventory
    assert inventory[inventory.index("--") :] == formatting[formatting.index("--") :]
    assert "./devtools/ leading.py" in formatting and "./src/a.py" in formatting
    assert "./old.py" not in formatting
    unit = steps[-1].argv
    for name in (
        "tests/repository/test_strong_components.py",
        "tests/repository/test_docs_index.py",
        "tests/api/test_marked_tick_admission.py",
        "tests/api/test_coprime_reverse_cut.py",
        "tests/repository/test_quality_failfast.py",
        "tests/repository/test_isabelle_format_snapshot.py",
        "tests/repository/test_scoped_ci.py",
        "tests/repository/test_pyright_policy.py",
        "tests/repository/test_isabelle_proof_index.py",
    ):
        assert name in unit
    executed: list[str] = []

    def run(step: Step) -> int:
        name = step.name
        executed.append(name)
        return int(name == "lint")

    outcomes = execute(steps, run)
    assert executed == ["toolchain", "inventory", "format", "lint"]
    assert outcomes[-1].status == "blocked"
    for invalid in ("not-a-commit", "--output=/tmp/unsafe", "0" * 40):
        with pytest.raises(ValueError, match="exact nonzero"):
            scoped_ci.plan(tmp_path, invalid, tip, tmp_path, _identity(tmp_path))
    with pytest.raises(subprocess.CalledProcessError):
        scoped_ci.plan(tmp_path, "f" * 40, tip, tmp_path, _identity(tmp_path))


def test_checkout_identity_refuses_wrong_head_gitlink_and_dirty_source(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def git(_root: Path, *args: str) -> bytes:
        if args == ("rev-parse", "HEAD"):
            return b"a" * 40 + b"\n"
        if args == ("rev-parse", "HEAD:verified_tooling"):
            return b"b" * 40 + b"\n"
        if args == ("rev-parse", "HEAD^{tree}"):
            return b"c" * 40 + b"\n"
        return b""

    monkeypatch.setattr(scoped_ci, "_git", git)
    with pytest.raises(ValueError, match="HEAD"):
        scoped_ci.checkout_identity(tmp_path, "d" * 40)
    with pytest.raises(ValueError, match="gitlink"):
        scoped_ci.checkout_identity(tmp_path, "a" * 40)

    def dirty(root: Path, *args: str) -> bytes:
        if root == tmp_path / "verified_tooling" and args == ("rev-parse", "HEAD"):
            return b"b" * 40 + b"\n"
        if root == tmp_path and args == (
            "status",
            "--porcelain",
            "--untracked-files=no",
        ):
            return b" M changed.py\n"
        return git(root, *args)

    monkeypatch.setattr(scoped_ci, "_git", dirty)
    with pytest.raises(ValueError, match="not clean"):
        scoped_ci.checkout_identity(tmp_path, "a" * 40)


def test_scoped_pyright_requires_complete_exact_clean_output(tmp_path: Path) -> None:
    import json

    (tmp_path / "pyproject.toml").write_text(
        '[project.optional-dependencies]\ndev=["pyright==1.1.414"]\n'
    )
    log = tmp_path / "pyright.log"
    command = ("guard", "--", "src/a.py", "src/b.py")
    summary: dict[str, object] = {
        "filesAnalyzed": 2,
        "errorCount": 0,
        "warningCount": 0,
        "informationCount": 0,
        "timeInSec": 0.1,
    }
    payload: dict[str, object] = {
        "version": "1.1.414",
        "generalDiagnostics": [],
        "summary": summary,
    }
    log.write_text(json.dumps(payload))
    assert scoped_ci.validate_scoped_pyright(tmp_path, log, command) == 0
    payload["version"] = "1.1.413"
    log.write_text(json.dumps(payload))
    assert scoped_ci.validate_scoped_pyright(tmp_path, log, command) == 1
    payload["version"] = "1.1.414"
    summary["filesAnalyzed"] = 1
    log.write_text(json.dumps(payload))
    assert scoped_ci.validate_scoped_pyright(tmp_path, log, command) == 1
    log.write_text("{")
    assert scoped_ci.validate_scoped_pyright(tmp_path, log, command) == 1


def test_plan_binds_parent_owned_configs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import pyright_policy

    monkeypatch.setattr(pyright_policy, "node_executable", lambda: Path("/node"))
    base, tip = _repo(tmp_path)
    configs = tuple(
        tmp_path / name for name in ("ruff.toml", "mypy.ini", "pyrightconfig.json")
    )
    assert len(configs) == 3
    steps = scoped_ci.plan(tmp_path, base, tip, tmp_path, _identity(tmp_path), configs)
    commands = {step.name: step.argv for step in steps}
    assert str(configs[0]) in commands["format"] and str(configs[0]) in commands["lint"]
    assert str(configs[1]) in commands["mypy"]
    assert str(configs[2]) in commands["pyright-0001"]


@pytest.mark.parametrize(
    "path",
    [
        "src/number_compiler/arithmetic/fields/radix_factors.py",
        "tests/support/radix_physical_cut.py",
        "unknown/input.py",
    ],
)
def test_scoped_dependency_only_change(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, path: str
) -> None:
    from devtools.checks import pyright_policy

    monkeypatch.setattr(pyright_policy, "node_executable", lambda: Path("/node"))
    _, base = _repo(tmp_path)
    target = tmp_path / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("x = 2\n")
    _git(tmp_path, "add", path)
    _git(tmp_path, "commit", "-qm", "dependency")
    tip = _git(tmp_path, "rev-parse", "HEAD")
    steps = scoped_ci.plan(tmp_path, base, tip, tmp_path, _identity(tmp_path))
    unit = steps[-1].argv
    assert unit.count("tests/api/test_coprime_reverse_cut.py") == 1
    assert ("proof-index" in {step.name for step in steps}) == path.startswith(
        "unknown/"
    )


def test_hosted_runner_matches_shared_platform() -> None:
    from verified_tooling.git_support.workflow_preflight import workflow_document

    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/scoped.yml"
    jobs = cast(
        dict[str, dict[str, object]], workflow_document(workflow.read_bytes())["jobs"]
    )
    row = scoped_ci.HOSTED.row()
    job = jobs[row["lane"]]
    assert job["runs-on"] == row["runner"]
    steps = cast(list[dict[str, object]], job["steps"])
    assert [
        cast(dict[str, str], step["with"])["python-version"]
        for step in steps
        if str(step.get("uses")).startswith("actions/setup-python@")
    ] == [row["python"]]


def test_scoped_plan_rejects_partial_success(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    identity = _identity(tmp_path)
    step = Step(
        "inventory",
        identity,
        ("ruff", "check", "--show-files", "--", "./a.py", "./b.py"),
    )
    monkeypatch.setattr(scoped_ci, "plan", Mock(return_value=(step,)))
    monkeypatch.setattr(scoped_ci, "checkout_identity", Mock(return_value=None))
    monkeypatch.setattr(scoped_ci, "_guard", Mock(return_value=0))
    (tmp_path / "inventory.log").write_text(str(tmp_path / "a.py") + "\n")
    with pytest.raises(ValueError, match="coverage mismatch"):
        scoped_ci.run_plan(
            tmp_path,
            tmp_path,
            tmp_path,
            "base",
            "tip",
            identity,
            (tmp_path, tmp_path, tmp_path),
        )


def test_wheel_matrix_requires_real_guest_and_all_native_hosts() -> None:
    from devtools.maintenance.platform_wheels import ROWS
    from verified_tooling.git_support.workflow_preflight import workflow_document

    workflow = Path(__file__).resolve().parents[2] / ".github/workflows/scoped.yml"
    jobs = cast(
        dict[str, dict[str, object]], workflow_document(workflow.read_bytes())["jobs"]
    )
    job = jobs["wheels"]
    strategy = cast(dict[str, object], job["strategy"])
    assert strategy == {"fail-fast": False, "matrix": {"include": ROWS}}
    assert job["runs-on"] == "${{ matrix.runner }}"
    assert {row["os"] for row in ROWS} == {"linux", "macos", "windows", "freebsd"}
    (guest,) = (row for row in ROWS if row["mode"] == "freebsd-vm")
    assert guest["release"] == "15.1"
    steps = cast(list[dict[str, object]], job["steps"])
    (vm,) = (
        step
        for step in steps
        if step.get("uses") == "./verified_tooling/.github/actions/freebsd"
    )
    assert cast(dict[str, str], vm["with"])["toolchain"] == "python-cxx"

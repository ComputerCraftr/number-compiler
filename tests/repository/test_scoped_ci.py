"""NC's hosted and local source plan select the same guarded work."""

import subprocess
from pathlib import Path

import pytest
from verified_tooling.ci_plan.plan import Identity, Step, execute

from devtools.maintenance import scoped_ci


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
        "docs/a.md",
        "src/a.py",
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
        tools=(("python", "test"),),
        profile="test",
        features=(),
        artifact="none",
        cap=1,
        cwd=str(root),
        environment_digest="d" * 64,
    )


def test_plan_matches_scoped_commands_and_refuses_failed_prerequisite(
    tmp_path: Path,
) -> None:
    base, tip = _repo(tmp_path)
    steps = scoped_ci.plan(tmp_path, base, tip, tmp_path, _identity(tmp_path))
    assert [step.name for step in steps] == [
        "toolchain",
        "format",
        "lint",
        "mypy",
        "pyright",
        "docs",
        "proof-index",
        "unit",
    ]
    formatting = steps[1].argv
    assert "./devtools/ leading.py" in formatting and "./src/a.py" in formatting
    assert "./old.py" not in formatting
    unit = steps[-1].argv
    for name in (
        "tests/repository/test_strong_components.py",
        "tests/repository/test_docs_index.py",
        "tests/api/test_marked_tick_admission.py",
        "tests/repository/test_quality_failfast.py",
        "tests/repository/test_isabelle_format_snapshot.py",
        "tests/repository/test_scoped_ci.py",
        "tests/repository/test_isabelle_proof_index.py",
    ):
        assert name in unit
    executed: list[str] = []

    def run(step: Step) -> int:
        name = step.name
        executed.append(name)
        return int(name == "lint")

    outcomes = execute(steps, run)
    assert executed == ["toolchain", "format", "lint"]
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

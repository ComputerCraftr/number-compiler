"""Persistent Isabelle cache admission and checkout lifecycle."""

import os
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from devtools.checks import release
from devtools.checks.isabelle_cache import isabelle_cache
from devtools.git_source import AcceptanceCheckoutError, acceptance_checkout, git_source
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import is_object_list
from tests.support.git_repositories import commit_fixture


def _repository(root: Path) -> Path:
    root.mkdir()
    (root / "theory.thy").write_text("theory Initial\n")
    commit_fixture(root, "initial")
    return root


@pytest.fixture
def cached_proof_cli(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[Path, Path]:
    repository = _repository(tmp_path / "repository")
    cache_path = tmp_path / "cache"
    monkeypatch.setattr(release, "repository_root", lambda: repository)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "release",
            "--suite",
            "proofs",
            "--acceptance",
            "--isabelle-cache",
            str(cache_path),
        ],
    )
    return repository, cache_path


def test_cache_keeps_checkout_path_across_revisions_and_retires(tmp_path: Path) -> None:
    repository = _repository(tmp_path / "repository")
    cache_path = tmp_path / "cache"
    paths: list[Path] = []
    revisions: list[str] = []
    for name in ("Initial", "Changed"):
        if name == "Changed":
            (repository / "theory.thy").write_text("theory Changed\n")
            commit_fixture(repository, "changed")
        with isabelle_cache(repository, cache_path) as cache:
            with acceptance_checkout(
                repository, cache.root, stable_name=True
            ) as checkout:
                paths.append(checkout)
                revisions.append(git_source(checkout).commit)
                (cache.home / "heap").write_text("retained")
            cache.retire()
    assert paths[0] == paths[1]
    assert revisions[0] != revisions[1]
    assert not paths[0].exists()
    assert (cache_path / "home" / "heap").read_text() == "retained"


def test_cache_refuses_concurrent_abandoned_and_foreign_repositories(
    tmp_path: Path,
) -> None:
    repository = _repository(tmp_path / "first")
    foreign = _repository(tmp_path / "second")
    cache_path = tmp_path / "cache"
    with isabelle_cache(repository, cache_path) as cache:
        with pytest.raises(AcceptanceCheckoutError, match="already in use"):
            with isabelle_cache(repository, cache_path):
                pytest.fail("concurrent access must fail")
        cache.retire()
    with pytest.raises(AcceptanceCheckoutError, match="another repository"):
        with isabelle_cache(foreign, cache_path):
            pytest.fail("foreign repository must fail")
    with isabelle_cache(repository, cache_path):
        pass
    with pytest.raises(AcceptanceCheckoutError, match="unresolved prior run"):
        with isabelle_cache(repository, cache_path):
            pytest.fail("unconfirmed cleanup must fail")


@pytest.mark.parametrize("name", ["home", "worktree", "active.json"])
def test_cache_refuses_symlinked_reserved_paths(tmp_path: Path, name: str) -> None:
    repository = _repository(tmp_path / "repository")
    cache_path = tmp_path / "cache"
    with isabelle_cache(repository, cache_path) as cache:
        cache.retire()
    if name == "home":
        (cache_path / name).rmdir()
    (cache_path / name).symlink_to(tmp_path / "missing")
    with pytest.raises(AcceptanceCheckoutError):
        with isabelle_cache(repository, cache_path):
            pytest.fail("symlinked reserved path must fail")


def test_cache_rejects_internal_path_without_creating_it(tmp_path: Path) -> None:
    repository = _repository(tmp_path / "repository")
    internal = repository / "unexpected" / "cache"
    with pytest.raises(AcceptanceCheckoutError, match="outside the repository"):
        with isabelle_cache(repository, internal):
            pytest.fail("internal cache must fail")
    assert not internal.parent.exists()
    assert not git_source(repository).dirty


def test_cache_rejects_nonregular_metadata_without_opening_it(tmp_path: Path) -> None:
    repository = _repository(tmp_path / "repository")
    cache_path = tmp_path / "cache"
    with isabelle_cache(repository, cache_path) as cache:
        cache.retire()
    (cache_path / "owner.json").unlink()
    os.mkfifo(cache_path / "owner.json")
    with pytest.raises(AcceptanceCheckoutError, match="regular file"):
        with isabelle_cache(repository, cache_path):
            pytest.fail("nonregular metadata must fail")


@pytest.mark.parametrize(
    ("steps", "reusable"),
    (
        ([{"cleanup_confirmed": True}], True),
        ([{"cleanup_confirmed": False}], False),
        ([{"cleanup_confirmed": None}], False),
        ([None], False),
    ),
)
def test_release_scopes_home_and_quarantines_unconfirmed_cleanup(
    cached_proof_cli: tuple[Path, Path],
    monkeypatch: pytest.MonkeyPatch,
    steps: list[object],
    reusable: bool,
) -> None:
    repository, cache_path = cached_proof_cli
    monkeypatch.setenv("USER_HOME", "original-home")
    certified: list[bool] = []
    closed: list[bool] = []
    failed: list[str] = []

    def run(
        checkout: Path, root: Path, _options: object, acceptance: bool
    ) -> tuple[int, object]:
        assert checkout == cache_path.resolve() / "worktree"
        assert root == repository.resolve()
        assert acceptance
        assert os.environ["USER_HOME"] == str(cache_path.resolve() / "home")
        assert git_source(checkout) == git_source(repository)
        evidence = SimpleNamespace(
            manifest={"steps": steps},
            mark_acceptance_complete=lambda: certified.append(True),
            mark_acceptance_failed=failed.append,
            close_durable=lambda: closed.append(True),
        )
        return 0, evidence

    monkeypatch.setattr(release, "run_release", run)
    assert release.main() == (0 if reusable else 1)
    assert os.environ["USER_HOME"] == "original-home"
    assert not (cache_path / "worktree").exists()
    assert (cache_path / "active.json").exists() is not reusable
    assert bool(certified) is reusable
    assert bool(failed) is not reusable
    assert closed == [True]


def test_release_refuses_source_moved_after_cache_admission(
    cached_proof_cli: tuple[Path, Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    _, cache_path = cached_proof_cli
    original = acceptance_checkout

    def changed_checkout(root: Path, parent: Path, *, stable_name: bool) -> object:
        (root / "theory.thy").write_text("theory Changed\n")
        commit_fixture(root, "changed")
        return original(root, parent, stable_name=stable_name)

    monkeypatch.setattr(release, "acceptance_checkout", changed_checkout)

    def unexpected_run(*_args: object) -> None:
        pytest.fail("must not run")

    monkeypatch.setattr(release, "run_release", unexpected_run)
    assert release.main() == 1
    assert (cache_path / "active.json").exists()


def test_rejected_registration_retires_proof_cache(
    cached_proof_cli: tuple[Path, Path], monkeypatch: pytest.MonkeyPatch
) -> None:
    repository, cache_path = cached_proof_cli
    root_file = repository / "proofs" / "isabelle" / "ROOT"
    root_file.parent.mkdir(parents=True)
    root_file.write_text(
        'session First in "shared" = HOL + theories Example\n'
        'session Second in "shared" = HOL + theories Example\n'
    )
    commit_fixture(repository, "duplicate session directories")
    observed: list[EvidenceRun] = []

    def tool_version(
        run: EvidenceRun, stage: str, *_args: object, **_kwargs: object
    ) -> bool:
        assert stage == "isabelle-version"
        observed.append(run)
        (run.path / "isabelle-version.log").write_text("Isabelle2026\n")
        run.record({"name": stage, "outcome": "completed", "cleanup_confirmed": True})
        return True

    monkeypatch.setattr(release, "execute", tool_version)
    assert release.main() == 1
    assert len(observed) == 1
    assert observed[0].manifest["outcome"] == "failed"
    steps = observed[0].manifest["steps"]
    assert is_object_list(steps)
    assert {
        "name": "proof-registration",
        "outcome": "rejected",
        "detail": "duplicate Isabelle session directory",
    } in steps
    assert not (cache_path / "active.json").exists()
    assert not (cache_path / "worktree").exists()


def test_research_cannot_reuse_landing_parent(tmp_path: Path) -> None:
    repository = _repository(tmp_path / "source")
    landing = tmp_path / "release"
    with isabelle_cache(repository, landing, landing=True) as owner:
        parent = owner.home / "Parent"
        parent.write_bytes(b"release heap")
        owner.retire()
    (repository / "theory.thy").write_text("theory Initial imports ChangedParent\n")
    commit_fixture(repository, "divergent same-named parent")
    with pytest.raises(AcceptanceCheckoutError, match="another lane"):
        with isabelle_cache(repository, landing):
            pytest.fail("research received a release heap")
    assert not (landing / "active.json").exists()
    with isabelle_cache(repository, tmp_path / "research") as owner:
        (owner.home / "Parent").write_bytes(b"research heap")
        owner.retire()
    assert parent.read_bytes() == b"release heap"

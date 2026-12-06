"""Explicit CRT audit inputs are guarded, source-pinned and reusable."""

import hashlib
from collections.abc import Mapping
from pathlib import Path

import pytest

from devtools.checks import isabelle_head_inputs
from devtools.checks.isabelle_cache import active_isabelle_cache, isabelle_cache
from devtools.checks.isabelle_session_inventory import check_proof_session_inventories
from devtools.checks.isabelle_syntax import Session
from devtools.checks.pyright_runner import ExecuteCommand
from devtools.checks.validation_policy import PYTHON_COMMAND, ExecutionPolicy
from devtools.git_source import acceptance_checkout, git_source
from devtools.runs import EvidenceRun
from tests.support.git_repositories import commit_fixture


@pytest.fixture
def contents(monkeypatch: pytest.MonkeyPatch) -> dict[str, bytes]:
    values = {name: name.encode() for name in isabelle_head_inputs.PINS}
    monkeypatch.setattr(
        isabelle_head_inputs,
        "PINS",
        {name: hashlib.sha256(value).hexdigest() for name, value in values.items()},
    )
    return values


def test_staging_generation_reuse_and_mutation(
    tmp_path: Path, contents: dict[str, bytes]
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")
    calls: list[str] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool:
        assert acceptance
        calls.append(name)
        target = Path(command[-1])
        for filename, data in contents.items():
            (target / filename).write_bytes(data)
        return True

    with isabelle_cache(repository, tmp_path / "cache") as cache:
        assert active_isabelle_cache() is cache
        with acceptance_checkout(repository, cache.root, stable_name=True) as checkout:
            with EvidenceRun(root=checkout, output_dir=tmp_path / "evidence") as run:
                assert isabelle_head_inputs.stage(run, acceptance=True, execute=execute)
                target = cache.root / "comma-head-source-input"
                target.chmod(0o750)
                for file in target.iterdir():
                    file.chmod(0o640)
                assert isabelle_head_inputs.stage(run, acceptance=True, execute=execute)
                assert calls == ["crt-head-input-generation"]
                (target / "heads.xml").chmod(0o660)
                with pytest.raises(ValueError, match="invalid CRT head input"):
                    isabelle_head_inputs.stage(run, acceptance=True, execute=execute)
                (target / "heads.xml").chmod(0o640)
                (target / "heads.xml").write_bytes(b"bad")
                with pytest.raises(ValueError, match="digest mismatch"):
                    isabelle_head_inputs.stage(run, acceptance=True, execute=execute)
                assert len(calls) == 1
        cache.retire()
    assert active_isabelle_cache() is None


def test_no_cache_refuses_before_generation(tmp_path: Path) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")
    calls: list[str] = []

    def unexpected(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool:
        calls.append(name)
        return False

    with EvidenceRun(root=repository, output_dir=tmp_path / "evidence") as run:
        with pytest.raises(ValueError, match="--isabelle-cache"):
            isabelle_head_inputs.stage(run, acceptance=True, execute=unexpected)
    assert not calls


def test_representative_bundle_generation_and_reuse(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")
    values = {name: name.encode() for name in isabelle_head_inputs.SHARED_PINS}
    monkeypatch.setattr(
        isabelle_head_inputs,
        "SHARED_PINS",
        {name: hashlib.sha256(value).hexdigest() for name, value in values.items()},
    )
    calls: list[str] = []

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool:
        assert acceptance
        assert command[-2:] == ("--format", "xml")
        calls.append(name)
        for path in map(Path, command[-4:-2]):
            path.write_bytes(values[path.name])
        return True

    with isabelle_cache(repository, tmp_path / "cache") as cache:
        with acceptance_checkout(repository, cache.root, stable_name=True) as checkout:
            with EvidenceRun(root=checkout, output_dir=tmp_path / "evidence") as run:
                assert isabelle_head_inputs.stage_representatives(
                    run, acceptance=True, execute=execute
                )
                assert isabelle_head_inputs.stage_representatives(
                    run, acceptance=True, execute=execute
                )
                assert calls == ["crt-representative-input-generation"]
                assert not (cache.root / "comma-head-source-input").exists()
                (cache.root / "comma-crt-shared-input" / "summary.xml").write_bytes(
                    b"bad"
                )
                with pytest.raises(ValueError, match="digest mismatch"):
                    isabelle_head_inputs.stage_representatives(
                        run, acceptance=True, execute=execute
                    )
        cache.retire()


def test_failed_guarded_generation_removes_only_its_staging_directory(
    tmp_path: Path, contents: dict[str, bytes]
) -> None:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")

    def fail(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool:
        assert name == "crt-head-input-generation"
        assert acceptance
        (Path(command[-1]) / "source.xml").write_bytes(contents["source.xml"])
        return False

    with isabelle_cache(repository, tmp_path / "cache") as cache:
        with acceptance_checkout(repository, cache.root, stable_name=True) as checkout:
            with EvidenceRun(root=checkout, output_dir=tmp_path / "evidence") as run:
                assert not isabelle_head_inputs.stage(
                    run, acceptance=True, execute=fail
                )
                assert not (cache.root / "comma-head-source-input").exists()
                assert not tuple(cache.root.glob(".crt-head-inputs-*"))
        cache.retire()


def test_default_release_does_not_request_head_inputs() -> None:
    from devtools.checks.isabelle_registry import discover_sessions, release_proof_roots
    from devtools.checks.isabelle_syntax import session_dependency_closure

    sessions = discover_sessions(Path("proofs/isabelle"))
    default = session_dependency_closure(sessions, release_proof_roots(sessions))
    selected = session_dependency_closure(sessions, ("Comma_CRT_N3_Row_Join",))
    representatives = session_dependency_closure(
        sessions, ("Comma_CRT_Rep35_Publisher",)
    )
    assert "Comma_CRT_Real_Heads_Source" not in default
    assert "Comma_CRT_Rep35_Publisher" not in default
    assert "Comma_CRT_Real_Heads_Source" in selected
    assert "Comma_CRT_Rep35_Publisher" in representatives
    assert "Comma_CRT_Real_Heads_Source" not in representatives


@pytest.mark.parametrize(
    ("acceptance", "has_cache", "expect_stage"),
    [(False, False, False), (True, False, False), (True, True, True)],
)
def test_selected_head_inventory_stages_only_with_live_acceptance_cache(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    acceptance: bool,
    has_cache: bool,
    expect_stage: bool,
) -> None:
    from devtools.checks import isabelle_cache

    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")
    calls: list[str] = []
    monkeypatch.setattr(
        isabelle_cache,
        "active_isabelle_cache",
        lambda: (
            isabelle_cache.IsabelleCache(tmp_path / "cache", git_source(repository))
            if has_cache
            else None
        ),
    )

    def stage(run: EvidenceRun, *, acceptance: bool, execute: ExecuteCommand) -> bool:
        calls.append("stage")
        return True

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy = PYTHON_COMMAND,
        *,
        acceptance: bool = False,
        record_fields: Mapping[str, object] | None = None,
        output_limit_bytes: int = 8 * 1024**2,
    ) -> bool:
        calls.append(name)
        return False

    monkeypatch.setattr(isabelle_head_inputs, "stage", stage)
    declared = (Session("Comma_CRT_Real_Heads_Source", Path("."), "Pure", (), ()),)
    with EvidenceRun(root=repository, output_dir=tmp_path / "evidence") as run:
        assert (
            check_proof_session_inventories(
                run,
                "isabelle",
                ("-d", ".", "Comma_CRT_Real_Heads_Source"),
                declared,
                ("Comma_CRT_Real_Heads_Source",),
                execute=execute,
                acceptance=acceptance,
            )
            is None
        )
    assert calls == (["stage"] if expect_stage else []) + ["proof-session-inventory"]


@pytest.mark.parametrize("mutation", ["directory", "file", "symlink", "hardlink"])
def test_untrusted_input_access_refused(
    tmp_path: Path, contents: dict[str, bytes], mutation: str
) -> None:
    target = tmp_path / "inputs"
    target.mkdir(mode=0o750)
    for name, data in contents.items():
        (target / name).write_bytes(data)
        (target / name).chmod(0o640)
    file = target / "heads.xml"
    if mutation == "directory":
        target.chmod(0o770)
    elif mutation == "file":
        file.chmod(0o660)
    elif mutation == "symlink":
        file.unlink()
        file.symlink_to(target / "source.xml")
    else:
        (tmp_path / "linked").hardlink_to(file)
    with pytest.raises(ValueError):
        isabelle_head_inputs.verify_inputs(target)

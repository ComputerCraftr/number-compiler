"""Explicit CRT audit inputs are guarded, source-pinned and reusable."""

import hashlib
from collections.abc import Iterator, Mapping
from pathlib import Path

import pytest

from devtools.checks import isabelle_head_inputs
from devtools.checks.isabelle_cache import (
    IsabelleCache,
    active_isabelle_cache,
    isabelle_cache,
)
from devtools.checks.isabelle_session_inventory import check_proof_session_inventories
from devtools.checks.isabelle_syntax import Session
from devtools.checks.pyright_runner import ExecuteCommand
from devtools.checks.validation_policy import PYTHON_COMMAND, ExecutionPolicy
from devtools.git_source import (
    PreserveAcceptanceCheckoutError,
    acceptance_checkout,
    git_source,
)
from devtools.runs import EvidenceRun
from tests.support.git_repositories import commit_fixture


@pytest.fixture
def repository(tmp_path: Path) -> Path:
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "source").write_text("pin", encoding="utf-8")
    commit_fixture(repository, "source")
    return repository


@pytest.fixture
def staged_run(
    repository: Path, tmp_path: Path
) -> Iterator[tuple[IsabelleCache, EvidenceRun]]:
    with isabelle_cache(repository, tmp_path / "cache") as cache:
        assert active_isabelle_cache() is cache
        with acceptance_checkout(repository, cache.root, stable_name=True) as checkout:
            with EvidenceRun(root=checkout, output_dir=tmp_path / "evidence") as run:
                yield cache, run
        cache.retire()
    assert active_isabelle_cache() is None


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
    staged_run: tuple[IsabelleCache, EvidenceRun], contents: dict[str, bytes]
) -> None:
    cache, run = staged_run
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


def test_no_cache_refuses_before_generation(repository: Path, tmp_path: Path) -> None:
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
    staged_run: tuple[IsabelleCache, EvidenceRun], monkeypatch: pytest.MonkeyPatch
) -> None:
    cache, run = staged_run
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

    assert isabelle_head_inputs.stage_representatives(
        run, acceptance=True, execute=execute
    )
    assert isabelle_head_inputs.stage_representatives(
        run, acceptance=True, execute=execute
    )
    assert calls == ["crt-representative-input-generation"]
    assert not (cache.root / "comma-head-source-input").exists()
    (cache.root / "comma-crt-shared-input" / "summary.xml").write_bytes(b"bad")
    with pytest.raises(ValueError, match="digest mismatch"):
        isabelle_head_inputs.stage_representatives(
            run, acceptance=True, execute=execute
        )


@pytest.mark.parametrize("cleanup_confirmed", [True, False])
def test_failed_generation_retains_only_unconfirmed_staging(
    staged_run: tuple[IsabelleCache, EvidenceRun],
    contents: dict[str, bytes],
    cleanup_confirmed: bool,
) -> None:
    cache, run = staged_run
    written: list[Path] = []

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
        partial = Path(command[-1]) / "source.xml"
        partial.write_bytes(contents["source.xml"])
        written.append(partial)
        if not cleanup_confirmed:
            raise PreserveAcceptanceCheckoutError(
                "descendant cleanup was not confirmed"
            )
        return False

    if cleanup_confirmed:
        assert not isabelle_head_inputs.stage(run, acceptance=True, execute=fail)
    else:
        with pytest.raises(
            PreserveAcceptanceCheckoutError, match="cleanup was not confirmed"
        ):
            isabelle_head_inputs.stage(run, acceptance=True, execute=fail)
    assert not (cache.root / "comma-head-source-input").exists()
    (partial,) = written
    if cleanup_confirmed:
        assert not partial.parent.exists()
    else:
        assert partial.read_bytes() == contents["source.xml"]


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
    repository: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    acceptance: bool,
    has_cache: bool,
    expect_stage: bool,
) -> None:
    from devtools.checks import isabelle_cache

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

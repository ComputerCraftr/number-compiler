"""Disposable checks for the package staging lease and recovery."""

import os
from collections.abc import Callable
from contextlib import ExitStack
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.checks import acceptance_native, package_scratch
from devtools.git_source import PreserveAcceptanceCheckoutError
from tests.support.private_attributes import private_test_attribute


def test_recover_only_finalized_unlocked_owned_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    designated = tmp_path / "designated.whl"
    designated.write_bytes(b"keep")
    live = package_scratch.claim_package_scratch(tmp_path)
    (live.path / "staging").write_text("active", encoding="utf-8")
    package_scratch.recover_package_scratch(tmp_path)
    assert live.path.is_dir()
    live.close(safe=False)
    package_scratch.recover_package_scratch(tmp_path)
    assert live.path.is_dir()

    ready = package_scratch.claim_package_scratch(tmp_path)
    ready.record["status"] = "finalized"
    writer = cast(Callable[..., Any], private_test_attribute(package_scratch, "_write"))
    writer(ready.fd, ready.record)
    package_scratch.recover_package_scratch(tmp_path)
    assert ready.path.is_dir()  # still locked
    os.write(ready.fd, b'{"status":')  # interrupted next receipt append
    os.close(ready.fd)  # process died after finalizing the receipt
    package_scratch.recover_package_scratch(tmp_path)
    assert not ready.path.exists()
    assert designated.read_bytes() == b"keep"


def test_cleanup_refuses_replaced_tree_and_live_children(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    guarded = package_scratch.claim_package_scratch(tmp_path)
    close = cast(
        Callable[..., Any],
        private_test_attribute(acceptance_native, "_close_package_scratch"),
    )
    with pytest.raises(PreserveAcceptanceCheckoutError):
        with ExitStack() as stack:
            stack.callback(close, guarded)
            raise PreserveAcceptanceCheckoutError("descendants not confirmed")
    package_scratch.recover_package_scratch(tmp_path)
    assert guarded.path.is_dir()

    lease = package_scratch.claim_package_scratch(tmp_path)
    lease.path.rename(tmp_path / "original")
    lease.path.mkdir(mode=0o700)
    (lease.path / "keep").write_text("unowned", encoding="utf-8")
    with pytest.raises(ValueError, match="replaced or exposed"):
        lease.close(safe=True)
    assert (lease.path / "keep").exists()


def test_package_failure_retires_but_sigterm_retains_active_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import signal
    import subprocess
    import sys
    from types import SimpleNamespace

    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    build = cast(
        Callable[..., Any],
        private_test_attribute(acceptance_native, "_build_verified_wheel"),
    )

    def refuse(*_args: object, **_kwargs: object) -> bool:
        return False

    assert (
        build(
            SimpleNamespace(durable=True, root=tmp_path, path=tmp_path),
            refuse,
            "native",
            retain_installation=True,
        )
        is None
    )
    markers = list(tmp_path.glob("package-*.json"))
    assert len(markers) == 1
    assert '"status": "retired"' in markers[0].read_text(encoding="utf-8")

    child = subprocess.Popen(
        [
            sys.executable,
            "-m",
            "tests.repository.package_scratch_child_fixture",
            str(tmp_path),
        ],
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert child.stdout is not None
        line = child.stdout.readline().strip()
        assert line
        active = Path(line)
        assert active.is_dir()
        child.terminate()
        assert child.wait(timeout=5) == -signal.SIGTERM
        package_scratch.recover_package_scratch(tmp_path)
        assert active.is_dir()
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=5)


def _inspect_fixture_holder(
    monkeypatch: pytest.MonkeyPatch, holder: Callable[[], tuple[int, Path] | None]
) -> None:
    # Limit the process set to the disposable fixture. The Darwin runner
    # cannot sample the system lsof executable's footprint.
    from devtools.checks.process_guard import process_snapshot
    from devtools.maintenance.process_usage import ProcessEvidence, paths_in_use

    def inspect(scope: Path) -> tuple[str, ...]:
        current = holder()
        processes: list[ProcessEvidence] = []
        if current is not None and current[0] in process_snapshot():
            processes.append(ProcessEvidence(current[1], (), ()))
        return paths_in_use(scope, processes)

    monkeypatch.setattr(package_scratch, "paths_in_use", inspect)


def test_dead_unexposed_owner_only_recovers_empty_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import signal
    import subprocess
    import sys

    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    fixture = Path(__file__).with_name("package_scratch_prepared_fixture.py")
    from devtools.paths import repository_root

    child = subprocess.Popen(
        [sys.executable, str(fixture), str(tmp_path)],
        env={**os.environ, "PYTHONPATH": str(repository_root())},
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        assert child.stdout is not None
        name = child.stdout.readline().strip()
        assert name.startswith("package-")
        unexposed = tmp_path / name
        package_scratch.recover_package_scratch(tmp_path)
        assert unexposed.is_dir()  # unlocked is insufficient while owner lives
        child.terminate()
        assert child.wait(timeout=5) == -signal.SIGTERM
        foreign = unexposed / "foreign"
        foreign.write_text("retain", encoding="utf-8")
        with pytest.raises(ValueError, match="not empty or owned"):
            package_scratch.recover_package_scratch(tmp_path)
        assert foreign.read_text(encoding="utf-8") == "retain"
        foreign.unlink()
        holder = subprocess.Popen(
            [
                sys.executable,
                str(
                    repository_root() / "tests/support/subprocess_probes/guard_child.py"
                ),
                "pid_sleep",
            ],
            cwd=unexposed,
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            assert holder.stdout is not None
            assert holder.stdout.readline().strip() == str(holder.pid)
            _inspect_fixture_holder(monkeypatch, lambda: (holder.pid, unexposed))
            package_scratch.recover_package_scratch(tmp_path)
            assert unexposed.is_dir()  # a surviving process has this cwd
        finally:
            holder.terminate()
            assert holder.wait(timeout=5) == -signal.SIGTERM
        package_scratch.recover_package_scratch(tmp_path)
        assert not unexposed.exists()
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=5)


@pytest.mark.parametrize(
    "fault",
    (
        "none",
        "sigkill",
        "reused_pid",
        "same_owner",
        "unconfirmed",
        "reference",
        "binary_reference",
        "run_reference",
        "live",
        "generation",
        "running",
        "promotion",
    ),
)
def test_failed_guard_recovers_only_with_source_and_reference_proof(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    import json
    import signal
    import subprocess
    import sys

    from devtools.paths import repository_root

    store = tmp_path / "store"
    store.mkdir(mode=0o700)
    registry = store / "package-scratch"

    def fixture_registry(_root: Path) -> Path:
        return registry

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    fixture = Path(__file__).with_name("package_scratch_failed_guard_fixture.py")
    result = subprocess.run(
        [sys.executable, "-B", str(fixture), str(store), fault],
        env={**os.environ, "PYTHONPATH": str(repository_root())},
        capture_output=True,
        text=True,
        check=False,
        timeout=10,
    )
    assert result.returncode == (-signal.SIGKILL if fault == "sigkill" else 42), (
        result.stderr
    )
    path = Path(result.stdout.strip())
    assert (path / "generated").is_file()
    run = store / "runs" / "failed-fixture"
    if fault in ("reused_pid", "same_owner"):
        from devtools.checks.process_guard import ProcessIdentity

        first = json.loads(path.with_suffix(".json").read_bytes().splitlines()[0])
        pid = first["owner"]["pid"]
        start = first["owner"]["start_time"]
        observed = start if fault == "same_owner" else start + "-later"

        def snapshot() -> dict[int, ProcessIdentity]:
            return {pid: ProcessIdentity(pid, 1, pid, "S", observed)}

        monkeypatch.setattr(package_scratch, "process_snapshot", snapshot)
    if fault == "unconfirmed":
        manifest_path = run / "manifest.json"
        guard_path = run / "package-native.json"
        manifest = json.loads(manifest_path.read_text())
        guard = json.loads(guard_path.read_text())
        guard["cleanup_confirmed"] = False
        manifest["steps"] = [guard]
        guard_path.write_text(json.dumps(guard))
        manifest_path.write_text(json.dumps(manifest))
    elif fault in ("generation", "running", "promotion"):
        manifest_path = run / "manifest.json"
        guard_path = run / "package-native.json"
        manifest = json.loads(manifest_path.read_text())
        guard = json.loads(guard_path.read_text())
        if fault == "generation":
            guard["package_scratch"]["generation"] = "b" * 32
            manifest["steps"] = [guard]
            guard_path.write_text(json.dumps(guard))
        elif fault == "running":
            manifest["outcome"] = "running"
        else:
            manifest["steps"].append({"name": "package-native-promotion"})
        manifest_path.write_text(json.dumps(manifest))
    elif fault == "reference":
        (store / "external-reference.json").write_text(json.dumps({"input": str(path)}))
    elif fault == "binary_reference":
        (store / "external-reference.bin").write_bytes(os.fsencode(path))
    elif fault == "run_reference":
        (run / "unreviewed.bin").write_bytes(os.fsencode(path))
    holder = None
    if fault == "live":
        holder = subprocess.Popen(
            [
                sys.executable,
                str(
                    repository_root() / "tests/support/subprocess_probes/guard_child.py"
                ),
                "pid_sleep",
            ],
            cwd=path,
            stdout=subprocess.PIPE,
            text=True,
        )
        assert holder.stdout is not None and holder.stdout.readline().strip() == str(
            holder.pid
        )
    _inspect_fixture_holder(
        monkeypatch, lambda: (holder.pid, path) if holder is not None else None
    )
    try:
        package_scratch.recover_package_scratch(store)
        assert path.exists() is (fault not in ("none", "sigkill", "reused_pid"))
        assert (run / "designated.whl").read_bytes() == b"keep"
    finally:
        if holder is not None:
            holder.terminate()
            assert holder.wait(timeout=5) == -signal.SIGTERM


def test_package_build_binds_guard_before_launch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from types import SimpleNamespace

    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    calls: list[dict[str, object]] = []

    def execute(
        _run: object, _name: str, command: tuple[str, ...], **options: object
    ) -> bool:
        from number_compiler.arithmetic.contracts.input_validation import (
            string_keyed_mapping,
        )

        fields = string_keyed_mapping(options.get("record_fields"))
        assert fields is not None
        checked = string_keyed_mapping(fields.get("package_scratch"))
        assert checked is not None
        binding = dict(checked)
        assert binding["run"] == tmp_path.name
        assert binding["kind"] == "native"
        assert command[-1] == str(Path(str(binding["scratch"])) / "package-native")
        calls.append(binding)
        return False

    build = cast(
        Callable[..., Any],
        private_test_attribute(acceptance_native, "_build_verified_wheel"),
    )
    run = SimpleNamespace(durable=True, root=tmp_path, path=tmp_path)
    assert build(run, execute, "native", retain_installation=True) is None
    assert len(calls) == 1 and len(str(calls[0]["generation"])) == 32
    assert not Path(str(calls[0]["scratch"])).exists()


def test_real_guard_binds_failed_child_to_scratch_generation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import release
    from devtools.runs import EvidenceRun
    from number_compiler.arithmetic.contracts.input_validation import (
        is_object_list,
        object_mapping,
    )
    from tests.support.git_repositories import commit_fixture

    repo = tmp_path / "repo"
    repo.mkdir()
    (repo / "sample.py").write_text("value = 1\n", encoding="utf-8")
    commit_fixture(repo)
    registry = tmp_path / "package-scratch"
    registry.mkdir(mode=0o700)

    def fixture_registry(_root: Path) -> Path:
        return registry

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    with EvidenceRun(
        root=repo, output_dir=tmp_path / "run", evidence_mode="acceptance"
    ) as run:
        lease = package_scratch.claim_package_scratch(repo)
        binding = lease.bind_guard(run.path, "native")
        command = (
            "/usr/bin/false",
            "-m",
            "devtools.checks.package_release",
            "--all-native-extensions",
            "--output-dir",
            str(lease.path / "package-native"),
        )
        try:
            assert not release.execute(
                run,
                "package-native",
                command,
                acceptance=True,
                record_fields={"package_scratch": binding},
            )
            steps = run.manifest["steps"]
            assert is_object_list(steps)
            step = object_mapping(steps[-1])
            assert step is not None
            assert step["package_scratch"] == binding
            assert step["process_outcome"] == "child_failed"
            assert step["child_returncode"] != 0
            assert step["cleanup_confirmed"] is True
            run.finish("failed")
        finally:
            lease.close(safe=True)


def test_scratch_storage_gate_checks_absence_and_replays(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import json
    import shutil

    def fixture_registry(_root: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    lease = package_scratch.claim_package_scratch(tmp_path)
    retained = tmp_path / "published.whl"
    retained.write_bytes(b"pending publication")
    payload = lease.path / "build.whl"
    payload.write_bytes(b"owned")
    (lease.path / "link").symlink_to(retained)
    allocated = sum(item.lstat().st_blocks * 512 for item in lease.path.iterdir())

    def no_cleanup(_path: Path) -> None:
        pass

    with monkeypatch.context() as patch:
        patch.setattr(shutil, "rmtree", no_cleanup)
        with pytest.raises(ValueError, match="survived cleanup"):
            lease.close(safe=True)
    assert payload.is_file()
    package_scratch.recover_package_scratch(tmp_path)
    package_scratch.recover_package_scratch(tmp_path)
    assert not lease.path.exists()
    assert retained.read_bytes() == b"pending publication"
    last = json.loads(lease.path.with_suffix(".json").read_bytes().splitlines()[-1])
    assert last["storage"] == {
        "before_entries": 2,
        "before_allocated_bytes": allocated,
        "after_entries": 0,
        "after_allocated_bytes": 0,
    }

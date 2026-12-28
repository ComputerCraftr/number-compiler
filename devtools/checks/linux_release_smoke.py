"""Run a fenced, offline Linux installed-wheel smoke with durable evidence.

This is a platform smoke, not a release-lane receipt. Source checkouts, build
inputs, and virtual environments stay in scratch; only verified outputs are
promoted into a fresh private run directory after guest retirement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path
from uuid import uuid4

from devtools.checks.artifact_promotion import (
    PromotionEvidence,
    promote_artifacts,
    snapshot_selected,
)
from devtools.checks.colima_retirement import ColimaFence, run_colima_turn
from devtools.checks.durable_receipts import (
    AnchoredRun,
    durable_receipt_root,
    ensure_private_run_store,
    read_validated_scratch,
)
from devtools.checks.guard_output import GuardResult
from devtools.checks.installed_distribution import validate_wheel_contents
from devtools.checks.process_guard import GuardLockBusy
from devtools.checks.proof_turn import TurnTimedOut
from devtools.checks.validation_policy import evidence_limits
from devtools.git_source import git_source, populate_offline_tools
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.kernels._native_build import EXTENSION_FLAGS

_IMAGE = re.compile(r"[^\s@]+@sha256:[0-9a-f]{64}\Z")
_SHA = re.compile(r"[0-9a-f]{64}\Z")
_REVISION = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?\Z")
_MAX_OUTPUT_FILES = 32
_MAX_OUTPUT_FILE_BYTES = 64 * 1024**2
_MAX_OUTPUT_BYTES = 128 * 1024**2
_CHECKERS = (
    "pyproject.toml",
    "devtools/checks/linux_release_guest.py",
    "devtools/checks/linux_installed_check.py",
    "tests/validation/runtime/linux_native_inventory.py",
    "tests/validation/runtime/comma_decimal_source_cases.py",
    "tests/validation/runtime/comma_powered_clock_installed_fixture.py",
    "tests/validation/runtime/collatz_tile_installed_fixture.py",
    "tests/validation/reversal/installed_exact_seeds_fixture.py",
)
_OPTIONAL = (
    "tests/validation/reversal/installed_zero_strip_owner_fixture.py",
    "tests/validation/reversal/staircase_installed_fixture.py",
    "tests/validation/reversal/installed_seed196_rail_fixture.py",
)


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ("git", "--no-optional-locks", "-C", str(repo), *args), text=True
    ).strip()


def check_source(repo: Path, revision: str) -> dict[str, str | bool]:
    if not _REVISION.fullmatch(revision):
        raise ValueError("expected a full lowercase Git commit ID")
    source = git_source(repo)
    if source.dirty or source.commit != revision:
        raise ValueError("source must be clean at the exact requested revision")
    return source.as_dict()


def checker_inventory(repo: Path) -> dict[str, str]:
    result: dict[str, str] = {}
    for name in (*_CHECKERS, *_OPTIONAL):
        path = repo / name
        if name in _OPTIONAL and not path.exists():
            continue
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or unsafe checker: {name}")
        _git(repo, "ls-files", "--error-unmatch", "--", name)
        data, digest = read_validated_scratch(path, 8 * 1024**2)
        if not data:
            raise ValueError(f"empty checker: {name}")
        result[name] = digest
    return result


def copy_wheelhouse(
    repo: Path, wheelhouse: Path, expected: str, target: Path
) -> dict[str, str]:
    if (
        wheelhouse.is_symlink()
        or not wheelhouse.is_dir()
        or not _SHA.fullmatch(expected)
    ):
        raise ValueError("invalid wheelhouse or build-wheel digest")
    files = list(wheelhouse.iterdir())
    build = tomllib.loads((repo / "pyproject.toml").read_text())["build-system"][
        "requires"
    ]
    if (
        len(build) != 1
        or not isinstance(build[0], str)
        or not build[0].startswith("setuptools==")
    ):
        raise ValueError("unsupported build dependency lock")
    prefix = "setuptools-" + build[0].removeprefix("setuptools==") + "-"
    if (
        len(files) != 1
        or not files[0].name.startswith(prefix)
        or not files[0].name.endswith(".whl")
    ):
        raise ValueError("wheelhouse does not match the tracked build lock")
    data, digest = read_validated_scratch(files[0], 64 * 1024**2)
    if digest != expected:
        raise ValueError("build wheel digest differs")
    target.mkdir(mode=0o700)
    (target / files[0].name).write_bytes(data)
    return {files[0].name: digest}


def image_identity(context: str, image: str) -> str:
    if not _IMAGE.fullmatch(image):
        raise ValueError("container image must use an explicit sha256 digest")
    payload = subprocess.check_output(
        ("docker", "--context", context, "image", "inspect", image),
        text=True,
        timeout=15,
    )
    rows: object = json.loads(payload)
    if not is_object_list(rows) or len(rows) != 1:
        raise ValueError("local image inspection failed")
    row = string_keyed_mapping(rows[0])
    if row is None:
        raise ValueError("local image inspection failed")
    identity, tags = row.get("Id"), row.get("RepoDigests")
    if (
        not isinstance(identity, str)
        or not re.fullmatch(r"sha256:[0-9a-f]{64}", identity)
        or not is_object_list(tags)
        or not any(
            isinstance(tag, str) and tag.rpartition("@")[2] == image.rpartition("@")[2]
            for tag in tags
        )
    ):
        raise ValueError("local image identity does not match its pinned digest")
    return identity


def tool_identity(name: str) -> dict[str, str]:
    selected = shutil.which(name)
    if selected is None:
        raise ValueError(f"required tool is unavailable: {name}")
    path = Path(selected).resolve(strict=True)
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(descriptor)
        if not stat.S_ISREG(before.st_mode) or before.st_uid not in (0, os.geteuid()):
            raise ValueError(f"required tool is not a trusted regular file: {name}")
        digest = hashlib.sha256()
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        after = os.fstat(descriptor)
        visible = path.lstat()
        if (
            not before.st_size
            or (
                before.st_dev,
                before.st_ino,
                before.st_size,
                before.st_mtime_ns,
                before.st_ctime_ns,
            )
            != (
                after.st_dev,
                after.st_ino,
                after.st_size,
                after.st_mtime_ns,
                after.st_ctime_ns,
            )
            or (visible.st_dev, visible.st_ino) != (after.st_dev, after.st_ino)
        ):
            raise ValueError(f"required tool changed while hashing: {name}")
    finally:
        os.close(descriptor)
    version = subprocess.check_output(
        (str(path), "--version"), text=True, timeout=15
    ).strip()
    return {"path": str(path), "sha256": digest.hexdigest(), "version": version}


def lock_identity(path: Path) -> tuple[int, int]:
    if not path.is_absolute() or path.is_symlink():
        raise ValueError("lease path must be an absolute non-symlink")
    descriptor = os.open(path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        info = os.fstat(descriptor)
        visible = path.lstat()
        if (
            not stat.S_ISREG(info.st_mode)
            or info.st_uid != os.geteuid()
            or info.st_mode & 0o022
            or info.st_nlink != 1
            or (info.st_dev, info.st_ino) != (visible.st_dev, visible.st_ino)
        ):
            raise ValueError("lease file is not a stable owned regular file")
        return info.st_dev, info.st_ino
    finally:
        os.close(descriptor)


def portable_provenance(
    promotion: dict[str, object],
    argv: tuple[str, ...],
    lock: Path,
    endpoint: str,
    tools: dict[str, dict[str, str]],
) -> dict[str, object]:
    """Retain bindings without embedding ephemeral host paths in the receipt."""
    if promotion.get("command") != list(argv):
        raise ValueError("promotion command does not match the guarded command")
    return {
        "promotion": {
            key: value for key, value in promotion.items() if key != "command"
        },
        "command_sha256": hashlib.sha256(
            json.dumps(argv, separators=(",", ":")).encode()
        ).hexdigest(),
        "lease_path_sha256": hashlib.sha256(os.fsencode(lock)).hexdigest(),
        "docker_endpoint_sha256": hashlib.sha256(endpoint.encode()).hexdigest(),
        "tools": {
            name: {
                "path_sha256": hashlib.sha256(os.fsencode(details["path"])).hexdigest(),
                "sha256": details["sha256"],
                "version": details["version"],
            }
            for name, details in tools.items()
        },
    }


def retire_confirmed_scratch(scratch: Path) -> None:
    """Remove disposable state after retirement, keeping only a bounded log."""
    for item in scratch.iterdir():
        if item.name == "linux.log":
            info = item.lstat()
            if (
                stat.S_ISREG(info.st_mode)
                and info.st_uid == os.geteuid()
                and info.st_size <= 8 * 1024**2
            ):
                continue
        if item.is_symlink() or not item.is_dir():
            item.unlink()
        else:
            shutil.rmtree(item)


def check_scratch_parent(parent: Path, repo: Path) -> Path:
    """Require a private, explicitly configured Colima-shared scratch parent."""
    if (
        not parent.is_absolute()
        or parent.is_symlink()
        or parent.resolve(strict=True) != parent
    ):
        raise ValueError("scratch parent must be an absolute non-symlink path")
    info = parent.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError("scratch parent must be owned and mode 0700")
    forbidden = [repo, durable_receipt_root(repo)]
    worktrees = _git(repo, "worktree", "list", "--porcelain").splitlines()
    forbidden.extend(
        Path(line[9:]).resolve() for line in worktrees if line.startswith("worktree ")
    )
    if any(
        parent == item or parent.is_relative_to(item) or item.is_relative_to(parent)
        for item in forbidden
    ):
        raise ValueError("scratch parent overlaps a worktree or durable store")
    return parent


def validate_outputs(
    root: Path,
    repo: Path,
    checkers: dict[str, str],
    architecture: str,
    python_minor: str,
) -> tuple[str, ...]:
    if not stat.S_ISDIR(root.lstat().st_mode):
        raise ValueError("guest output root is not an ordinary directory")
    allowed = re.compile(
        r"(?:native|pure)/[^/]+\.whl|(?:native|pure)-(?:entry\.json|inventory\.json|[25]-[01]\.band)|system\.txt|architecture\.txt|python-version\.txt\Z"
    )
    files: list[str] = []
    total = 0
    pending = [(root, "")]
    while pending:
        directory, prefix = pending.pop()
        with os.scandir(directory) as entries:
            for entry in entries:
                relative = prefix + entry.name
                info = entry.stat(follow_symlinks=False)
                if stat.S_ISDIR(info.st_mode):
                    if prefix or entry.name not in {"native", "pure"}:
                        raise ValueError(f"unexpected output directory: {relative}")
                    pending.append((Path(entry.path), relative + "/"))
                    continue
                if not stat.S_ISREG(info.st_mode) or not allowed.fullmatch(relative):
                    raise ValueError(f"unexpected output: {relative}")
                files.append(relative)
                total += info.st_size
                if (
                    len(files) > _MAX_OUTPUT_FILES
                    or info.st_size > _MAX_OUTPUT_FILE_BYTES
                    or total > _MAX_OUTPUT_BYTES
                ):
                    raise ValueError("guest output exceeds its file or byte budget")
    required = {"system.txt", "architecture.txt", "python-version.txt"}
    guest_suffix: str | None = None
    for mode in ("native", "pure"):
        wheels = [
            name
            for name in files
            if name.startswith(mode + "/") and name.endswith(".whl")
        ]
        if len(wheels) != 1:
            raise ValueError(f"expected exactly one {mode} wheel")
        required.update({f"{mode}-entry.json", f"{mode}-inventory.json"})
        report = string_keyed_mapping(
            json.loads((root / f"{mode}-inventory.json").read_text())
        )
        expected_modules = {name: mode == "native" for name in sorted(EXTENSION_FLAGS)}
        suffix = report.get("extension_suffix") if report is not None else None
        expected_suffix = (
            f".cpython-{python_minor.replace('.', '')}-{architecture}-linux-gnu.so"
        )
        if not isinstance(suffix, str) or suffix != expected_suffix:
            raise ValueError("guest extension suffix is not a supported Linux ABI")
        if guest_suffix is not None and guest_suffix != suffix:
            raise ValueError("native and pure guest ABIs differ")
        guest_suffix = suffix
        modules = (
            string_keyed_mapping(report.get("extensions"))
            if report is not None
            else None
        )
        if (
            report is None
            or type(report.get("native_calls")) is not int
            or modules is None
            or any(type(value) is not bool for value in modules.values())
            or len(expected_modules) != 7
            or report
            != {
                "mode": mode,
                "extensions": expected_modules,
                "native_calls": 1 if mode == "native" else 0,
                "extension_suffix": suffix,
            }
        ):
            raise ValueError(f"{mode} installed inventory or dispatch differs")
        validate_wheel_contents(
            root / wheels[0],
            repo / "src",
            extensions=tuple(EXTENSION_FLAGS) if mode == "native" else (),
            extension_suffix=suffix,
        )
        if _OPTIONAL[0] in checkers:
            for factor in (2, 5):
                first = root / f"{mode}-{factor}-0.band"
                second = root / f"{mode}-{factor}-1.band"
                required.update({first.name, second.name})
                if not first.is_file() or first.read_bytes() != second.read_bytes():
                    raise ValueError("zero-strip control outputs differ")
    if not required <= set(files):
        raise ValueError("required installed outputs are missing")
    native_entry = json.loads((root / "native-entry.json").read_text())
    pure_entry = json.loads((root / "pure-entry.json").read_text())
    try:
        native_band = native_entry["info"]["spatial.decimal-band"]
        pure_band = pure_entry["info"]["spatial.decimal-band"]
    except (KeyError, TypeError) as error:
        raise ValueError("installed Entry outputs lack a decimal band") from error
    if native_band != pure_band or not isinstance(native_band, dict):
        raise ValueError("native and pure installed Entry bands differ")
    if (
        (root / "system.txt").read_text().strip() != "Linux"
        or (root / "architecture.txt").read_text().strip() != architecture
        or not re.fullmatch(
            r"Python " + re.escape(python_minor) + r"\.[0-9]+",
            (root / "python-version.txt").read_text().strip(),
        )
    ):
        raise ValueError("guest platform identity is missing")
    return tuple(sorted(files))


def run(
    repo: Path,
    revision: str,
    wheelhouse: Path,
    wheel_sha: str,
    image: str,
    lock: Path,
    context: str,
    scratch_parent: Path,
    architecture: str,
    python_minor: str,
) -> Path:
    repo = repo.resolve(strict=True)
    if not re.fullmatch(r"[a-z0-9_]+", architecture) or not re.fullmatch(
        r"3\.[0-9]+", python_minor
    ):
        raise ValueError("invalid expected guest architecture or Python minor")
    scratch_parent = check_scratch_parent(scratch_parent, repo)
    parent_info = scratch_parent.stat()
    parent_identity = (parent_info.st_dev, parent_info.st_ino)
    source = check_source(repo, revision)
    started_environment = hashlib.sha256(
        json.dumps(dict(os.environ), sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    checkers = checker_inventory(repo)
    resolved_image = image_identity(context, image)
    tools = {
        name: tool_identity(binary)
        for name, binary in (
            ("git", "git"),
            ("docker", "docker"),
            ("python", sys.executable),
        )
    }
    lease = lock_identity(lock)
    scratch = Path(
        tempfile.mkdtemp(prefix="number-compiler-linux-smoke-", dir=scratch_parent)
    )
    scratch_info = scratch.lstat()

    def check_scratch_binding() -> None:
        current_parent = check_scratch_parent(scratch_parent, repo).stat()
        current = scratch.lstat()
        if (
            (current_parent.st_dev, current_parent.st_ino) != parent_identity
            or scratch.is_symlink()
            or scratch.resolve(strict=True).parent != scratch_parent
            or (current.st_dev, current.st_ino)
            != (scratch_info.st_dev, scratch_info.st_ino)
            or current.st_uid != os.geteuid()
            or stat.S_IMODE(current.st_mode) != 0o700
        ):
            raise ValueError("scratch directory or parent changed")

    completed = False
    retired = False
    try:
        check_scratch_binding()
        clone, deps, artifacts = (
            scratch / "source",
            scratch / "deps",
            scratch / "artifacts",
        )
        pinned_wheel = copy_wheelhouse(repo, wheelhouse, wheel_sha, deps)
        subprocess.run(
            (
                "git",
                "clone",
                "--quiet",
                "--no-local",
                "--no-checkout",
                str(repo),
                str(clone),
            ),
            check=True,
        )
        subprocess.run(
            ("git", "-C", str(clone), "checkout", "--quiet", "--detach", revision),
            check=True,
        )
        populate_offline_tools(repo, clone)
        if (
            check_source(clone, revision) != source
            or checker_inventory(clone) != checkers
        ):
            raise ValueError("scratch source differs from the pinned source")
        if (clone / "proofs/certificates").exists():
            raise ValueError("external certificate input is not allowed")
        artifacts.mkdir(mode=0o700)
        for mode in ("native", "pure"):
            (artifacts / mode).mkdir(mode=0o700)
        fence = ColimaFence.prepare(context, scratch)
        command = (
            "python3",
            "-B",
            "/source/devtools/checks/linux_release_guest.py",
            revision,
        )
        mounts = (
            (clone, "/source", True),
            (deps, "/deps", True),
            (artifacts, "/evidence", False),
        )
        argv = fence.argv(resolved_image, command, mounts=mounts)
        check_source(repo, revision)
        check_scratch_binding()
        verified_guards: list[GuardResult] = []
        try:
            code = run_colima_turn(
                fence,
                resolved_image,
                command,
                repo,
                lock,
                scratch / "linux.log",
                mounts=mounts,
                slot=600,
                expected_lock_identity=lease,
                completed_guard=verified_guards.append,
            )
        except (GuardLockBusy, TurnTimedOut):
            # These cases prove no worker started or the fenced guest retired.
            retired = True
            raise
        retired = True
        if (
            code != 0
            or check_source(repo, revision) != source
            or check_source(clone, revision) != source
            or lock_identity(lock) != lease
            or checker_inventory(repo) != checkers
            or checker_inventory(clone) != checkers
            or {name: tool_identity(details["path"]) for name, details in tools.items()}
            != tools
        ):
            raise ValueError("guest failed or pinned source, checker, or lease changed")
        check_scratch_binding()
        container_bytes, _ = read_validated_scratch(fence.cidfile, 1024)
        container_id = container_bytes.decode("ascii").strip()
        if not re.fullmatch(r"[0-9a-f]{64}", container_id):
            raise ValueError("retired guest has an invalid container identity")
        names = validate_outputs(artifacts, repo, checkers, architecture, python_minor)
        with tempfile.TemporaryDirectory(
            prefix="number-compiler-linux-validated-"
        ) as temporary:
            snapshot = Path(temporary)
            selected = tuple(f"artifacts/{name}" for name in names) + ("linux.log",)
            inventory = snapshot_selected(
                scratch,
                snapshot,
                selected,
                max_files=_MAX_OUTPUT_FILES + 1,
                max_file_bytes=_MAX_OUTPUT_FILE_BYTES,
                max_total_bytes=_MAX_OUTPUT_BYTES + 8 * 1024**2,
            )
            check_scratch_binding()
            validate_outputs(
                snapshot / "artifacts", repo, checkers, architecture, python_minor
            )
            run_root = ensure_private_run_store(repo) / ("linux-smoke-" + uuid4().hex)
            owner = AnchoredRun(run_root, repo)
            try:
                facts = PromotionEvidence(argv, source, source, "completed", 0, True)
                promotion = promote_artifacts(snapshot, owner, inventory, facts)
                if (
                    check_source(repo, revision) != source
                    or lock_identity(lock) != lease
                ):
                    raise ValueError(
                        "source or lease changed during evidence promotion"
                    )
                check_scratch_binding()
                provenance = portable_provenance(
                    promotion, argv, lock, fence.endpoint, tools
                )
                receipt = {
                    "schema": 1,
                    "scope": "installed-linux-smoke-only",
                    "source": source,
                    "image": image,
                    "image_id": resolved_image,
                    "context": context,
                    "guest_architecture": architecture,
                    "guest_python_minor": python_minor,
                    "docker_daemon_id": fence.daemon_id,
                    "container_name": fence.name,
                    "container_id": container_id,
                    "fence_nonce": fence.nonce,
                    "wheelhouse": pinned_wheel,
                    "checker_inventory": checkers,
                    "optional_checks": {
                        "zero_strip": _OPTIONAL[0] in checkers,
                        "staircase": _OPTIONAL[1] in checkers,
                        "seed196_rail": _OPTIONAL[2] in checkers,
                    },
                    "lease_identity": list(lease),
                    "host_python": sys.version,
                    "policy": evidence_limits(),
                    "guest_retired": True,
                    "exit_code": code,
                    "slot_seconds": 600,
                    **provenance,
                }
                encoded = (
                    json.dumps(receipt, sort_keys=True, indent=2) + "\n"
                ).encode()
                if b"/tmp" in encoded or b"/var/folders" in encoded:
                    raise ValueError("durable Linux receipt contains an ephemeral path")
                owner.write(
                    "receipt.json",
                    encoded,
                    replace=False,
                )
                if len(verified_guards) != 1:
                    raise ValueError("missing successful guarded Colima result")
                from devtools.checks.colima_reuse import issue_colima_origin

                issue_colima_origin(
                    owner,
                    context=context,
                    image=image,
                    arch=architecture,
                    minor=python_minor,
                    lock=lock,
                    wheelhouse=wheelhouse,
                    wheel_sha=wheel_sha,
                    started_environment_sha256=started_environment,
                    fence=fence,
                    argv=argv,
                    guard=verified_guards[0],
                )
            finally:
                owner.close()
        completed = True
        return run_root
    finally:
        if completed:
            check_scratch_binding()
            shutil.rmtree(scratch)
        elif retired:
            try:
                check_scratch_binding()
                retire_confirmed_scratch(scratch)
                check_scratch_binding()
                print(
                    f"Linux smoke failed after retirement; bounded log retained at {scratch}",
                    file=sys.stderr,
                    flush=True,
                )
            except (OSError, ValueError):
                print(
                    f"Linux smoke retired but scratch cleanup could not be verified at {scratch}",
                    file=sys.stderr,
                    flush=True,
                )
        else:
            print(
                f"Linux smoke not completed; scratch retained at {scratch}",
                file=sys.stderr,
                flush=True,
            )


def _main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--revision", required=True)
    parser.add_argument("--wheelhouse", type=Path, required=True)
    parser.add_argument("--build-wheel-sha256", required=True)
    parser.add_argument("--image", required=True)
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--context", default="colima")
    parser.add_argument("--scratch-parent", type=Path, required=True)
    parser.add_argument("--architecture", required=True)
    parser.add_argument("--python-minor", required=True)
    parser.add_argument(
        "--verify-reuse",
        type=Path,
        help="Verify an original smoke without starting a guest",
    )
    parser.add_argument("--native-wheel", type=Path)
    parser.add_argument("--pure-wheel", type=Path)
    args = parser.parse_args(argv)
    if any(
        path is not None
        for path in (args.verify_reuse, args.native_wheel, args.pure_wheel)
    ):
        if not all((args.verify_reuse, args.native_wheel, args.pure_wheel)):
            parser.error("reuse requires an original smoke and both candidate wheels")
        from devtools.checks.colima_reuse import verify_colima_reuse

        repo = args.repo.resolve(strict=True)
        source = check_source(repo, args.revision)
        result = verify_colima_reuse(
            args.verify_reuse,
            repo,
            {"native": args.native_wheel, "pure": args.pure_wheel},
            context=args.context,
            image=args.image,
            arch=args.architecture,
            minor=args.python_minor,
            lock=args.lock,
            wheelhouse=args.wheelhouse,
            wheel_sha=args.build_wheel_sha256,
        )
        if check_source(repo, args.revision) != source:
            raise ValueError("source changed while verifying Colima evidence")
        print(
            json.dumps(
                {
                    "scope": "installed-linux-smoke-only",
                    "revision": args.revision,
                    "original_run": args.verify_reuse.name,
                    **result,
                },
                sort_keys=True,
            )
        )
        return 0
    from devtools.checks.main_landing import landing_identity

    landing_identity(args.repo, args.revision)
    print(
        run(
            args.repo,
            args.revision,
            args.wheelhouse,
            args.build_wheel_sha256,
            args.image,
            args.lock,
            args.context,
            args.scratch_parent,
            args.architecture,
            args.python_minor,
        )
    )
    return 0


def main(argv: list[str]) -> int:
    """Run the CLI with the same effective environment as detached owners."""
    from devtools.checks.detached_release import supervisor_environment

    original = dict(os.environ)
    effective = supervisor_environment()
    try:
        os.environ.clear()
        os.environ.update(effective)
        return _main(argv)
    finally:
        os.environ.clear()
        os.environ.update(original)

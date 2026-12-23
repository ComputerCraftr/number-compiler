"""Portable installed environment records stay verifiable."""

from pathlib import Path

import pytest


def test_portable_installed_record_detects_changes(tmp_path: Path) -> None:
    import base64
    import hashlib

    from devtools.checks.shard_reuse_inputs import portable_venv_digest

    def installed(root: Path) -> tuple[Path, Path]:
        site = root / "lib/site-packages"
        module = site / "number_compiler/__init__.py"
        module.parent.mkdir(parents=True)
        module.write_text("value = 1\n")
        console = root / "bin/compiler"
        console.parent.mkdir()
        console.write_text(f"#!{root}/bin/python\n")
        record = site / "number_compiler-1.dist-info/RECORD"
        record.parent.mkdir()

        def row(name: str, data: bytes) -> str:
            digest = (
                base64.urlsafe_b64encode(hashlib.sha256(data).digest())
                .decode()
                .rstrip("=")
            )
            return f"{name},sha256={digest},{len(data)}\n"

        record.write_text(
            row("number_compiler/__init__.py", module.read_bytes())
            + row("../../bin/compiler", console.read_bytes())
            + "number_compiler-1.dist-info/RECORD,,\n"
        )
        return module, record

    first = tmp_path / "one/env"
    second = tmp_path / "two/env"
    installed(first)
    module, record = installed(second)
    expected = portable_venv_digest(first)
    assert portable_venv_digest(second) == expected
    original = module.read_bytes()
    module.write_bytes(original + b"# changed\n")
    with pytest.raises(ValueError, match="RECORD"):
        portable_venv_digest(second)
    module.write_bytes(original)
    record.write_text(record.read_text().replace("sha256=", "sha256=X", 1))
    with pytest.raises(ValueError, match="RECORD"):
        portable_venv_digest(second)


def test_installed_url_is_bound_to_exact_wheel(tmp_path: Path) -> None:
    import json

    from devtools.checks.shard_reuse_inputs import portable_venv_digest

    digest = "d" * 64
    record = tmp_path / "example.dist-info/direct_url.json"
    record.parent.mkdir()
    observed: list[str] = []
    for directory in ("first", "next"):
        record.write_text(
            json.dumps(
                {
                    "archive_info": {"hashes": {"sha256": digest}},
                    "url": f"file:///stage/{directory}/fixture.whl",
                }
            )
        )
        observed.append(portable_venv_digest(tmp_path, wheel_sha256=digest))
    assert observed[0] == observed[1]
    with pytest.raises(ValueError, match="archive identity"):
        portable_venv_digest(tmp_path, wheel_sha256="0" * 64)


def test_only_runner_scratch_is_portable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import os

    from devtools.checks import durable_receipts
    from devtools.checks.release_budget import release_scratch
    from devtools.checks.shard_reuse_inputs import portable_environment

    def store(_: Path) -> Path:
        return tmp_path.resolve() / "store/runs"

    monkeypatch.setattr(durable_receipts, "ensure_private_run_store", store)
    base = {
        "NUMBER_COMPILER_ACCEPTANCE_ROOT": str(tmp_path.resolve()),
        "PYTHONPATH": str(tmp_path.resolve() / "src"),
    }
    observations: list[str] = []
    for _ in range(2):
        with release_scratch(tmp_path):
            environment = dict(base, TMPDIR=os.environ["TMPDIR"])
            observations.append(portable_environment(environment, tmp_path))
        assert portable_environment(environment, tmp_path) != observations[-1]
    assert observations[0] == observations[1]

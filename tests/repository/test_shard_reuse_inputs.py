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

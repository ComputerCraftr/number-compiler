"""Portable evidence path and trust-anchor refusal regressions."""

import hashlib
import json
from pathlib import Path

import pytest

from devtools.checks.portable_release_join import pinned_json, read_safe


def test_refuses_traversal_and_symlinks(tmp_path: Path) -> None:
    target = tmp_path / "target"
    target.write_text("payload")
    link = tmp_path / "link"
    link.symlink_to(target)
    for path in ("../target", "/target", "link", "x/../target"):
        with pytest.raises(ValueError):
            read_safe(tmp_path, path)


def test_pinned_manifest_rejects_modified_bytes(tmp_path: Path) -> None:
    path = tmp_path / "manifest.json"
    payload = json.dumps({"state": "valid"}).encode()
    path.write_bytes(payload)
    pin = hashlib.sha256(payload).hexdigest()
    assert pinned_json(tmp_path, "manifest.json", pin) == {"state": "valid"}
    path.write_text('{"state":"valid"}')
    with pytest.raises(ValueError, match="digest"):
        pinned_json(tmp_path, "manifest.json", pin)


def test_synthetic_join_refuses_tampering(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import io
    import shutil
    import zipfile

    import devtools.checks.portable_release_join as verifier

    source = {"git_commit": "synthetic", "git_dirty": False}
    proof_bytes = b"kernel export fixture"
    memory = io.BytesIO()
    with zipfile.ZipFile(memory, "w") as archive:
        archive.writestr("number_compiler/kernels/proof.json", proof_bytes)
    wheel_bytes = memory.getvalue()

    def digest(value: bytes) -> str:
        return hashlib.sha256(value).hexdigest()

    def put(relative: str, value: bytes) -> None:
        path = tmp_path / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(value)

    def encoded(value: object) -> bytes:
        return json.dumps(value, sort_keys=True).encode()

    def changed_current_catalog() -> None:
        raise AssertionError("historical verification consulted current catalog")

    import devtools.checks.release_export_catalog as current_catalog

    monkeypatch.setattr(current_catalog, "release_exports", changed_current_catalog)
    put("runs/p/w.whl", wheel_bytes)
    put("runs/q/proof.json", proof_bytes)
    wheel = {"path": "w.whl", "sha256": digest(wheel_bytes), "file_identity": [1, 2, 3]}
    export = {
        "name": "proof",
        "package_path": "kernels/proof.json",
        "path": "proof.json",
        "sha256": digest(proof_bytes),
    }
    artifacts = {
        "p": [{"path": "w.whl", "sha256": digest(wheel_bytes)}],
        "q": [{"path": "proof.json", "sha256": digest(proof_bytes)}],
    }
    manifest = {
        "git_source_before": source,
        "git_source_after": source,
        "acceptance_verified": True,
        "outcome": "completed",
        "limits": {},
        "tool_versions": {},
    }
    manifest_bytes = encoded(manifest)
    manifests = {name: digest(manifest_bytes) for name in ("p", "q")}
    for name in manifests:
        put(f"runs/{name}/manifest.json", manifest_bytes)
    wheels = {"native": wheel, "pure": wheel}
    validations = {
        "p": {
            "source": source,
            "scope": "full",
            "artifacts": artifacts["p"],
            "wheels": wheels,
        },
        "q": {
            "source": source,
            "scope": "full",
            "artifacts": artifacts["q"],
            "exports": [export],
        },
    }
    pins = {}
    for name, lane in (("p", "python"), ("q", "proofs")):
        origin = encoded(
            {
                "schema": 1,
                "lane": lane,
                "run_directory": name,
                "manifest_sha256": manifests[name],
                "source": source,
                "validation": validations[name],
            }
        )
        put(f"origins/{name}.json", origin)
        pins[name] = digest(origin)
    join = encoded(
        {
            "acceptance_verified": True,
            "outcome": "completed",
            "limits": {},
            "tool_versions": {},
            "steps": [
                {
                    "name": "release-lane-join",
                    "outcome": "joined",
                    "source": source,
                    "python_receipt": "p",
                    "proof_receipt": "q",
                    "python_manifest_sha256": manifests["p"],
                    "proof_manifest_sha256": manifests["q"],
                    "python_wheels": wheels,
                    "proof_exports": [export],
                }
            ],
        }
    )
    put("runs/j/manifest.json", join)
    arguments = (tmp_path, "runs/j/manifest.json", digest(join), pins["p"], pins["q"])
    assert verifier.verify(*arguments)["source"] == source
    relocated = tmp_path / "relocated"
    for directory in ("runs", "origins"):
        shutil.copytree(tmp_path / directory, relocated / directory)
    assert (
        verifier.verify(
            relocated, "runs/j/manifest.json", digest(join), pins["p"], pins["q"]
        )["source"]
        == source
    )
    (relocated / "runs/p/w.whl").unlink()
    assert (tmp_path / "runs/p/w.whl").read_bytes() == wheel_bytes
    monkeypatch.chdir(tmp_path)
    with pytest.raises(ValueError, match="missing evidence"):
        verifier.verify(
            relocated, "runs/j/manifest.json", digest(join), pins["p"], pins["q"]
        )
    assert verifier.verify(*arguments)["source"] == source

    altered = json.loads(join)
    altered["steps"][0]["proof_exports"] = []
    altered_bytes = encoded(altered)
    put("runs/j/manifest.json", altered_bytes)
    with pytest.raises(ValueError, match="inventory"):
        verifier.verify(
            tmp_path,
            "runs/j/manifest.json",
            digest(altered_bytes),
            pins["p"],
            pins["q"],
        )
    put("runs/j/manifest.json", join)
    put("runs/q/proof.json", b"tampered")
    with pytest.raises(ValueError, match="artifact digest"):
        verifier.verify(*arguments)
    put("runs/q/proof.json", proof_bytes)
    put("runs/p/w.whl", b"tampered")
    with pytest.raises(ValueError, match="artifact digest"):
        verifier.verify(*arguments)
    put("runs/p/w.whl", wheel_bytes)
    put("runs/p/manifest.json", b"{}")
    with pytest.raises(ValueError, match="digest"):
        verifier.verify(*arguments)
    put("runs/p/manifest.json", manifest_bytes)
    put("runs/j/manifest.json", b"{}")
    with pytest.raises(ValueError, match="digest"):
        verifier.verify(*arguments)
    put("runs/j/manifest.json", join)
    (tmp_path / "runs/q/proof.json").unlink()
    (tmp_path / "runs/q/proof.json").symlink_to(tmp_path / "runs/p/w.whl")
    with pytest.raises(ValueError, match="unsafe"):
        verifier.verify(*arguments)
    (tmp_path / "runs/q/proof.json").unlink()
    put("runs/q/proof.json", proof_bytes)
    put("origins/p.json", b"{}")
    with pytest.raises(ValueError, match="digest"):
        verifier.verify(*arguments)

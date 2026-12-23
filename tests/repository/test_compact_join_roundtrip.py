"""Portable archival tests create their own source and receipt evidence."""

from __future__ import annotations

import io
import shutil
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path

from devtools.checks.compact_join import dump, pack, restore
from devtools.checks.portable_release_join import digest, verify


class CompactJoinRoundTrip(unittest.TestCase):
    def test_round_trip_without_original_receipt_files(self) -> None:
        parent = Path.home() / ".local/share/number-compiler/test-receipts"
        parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        with tempfile.TemporaryDirectory(prefix="compact-test-", dir=parent) as name:
            base = Path(name)
            repo = base / "source"
            repo.mkdir()

            def git(*args: str) -> str:
                return subprocess.run(
                    ("git", "-C", str(repo), *args),
                    check=True,
                    capture_output=True,
                    text=True,
                ).stdout.strip()

            git("init", "-q")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            for dirname in ("src", "devtools", "tests", "proofs"):
                (repo / dirname).mkdir()
                (repo / dirname / "fixture.txt").write_text(dirname)
            git("add", ".")
            git("commit", "-qm", "test fixture")
            source = {
                "git_commit": git("rev-parse", "HEAD"),
                "git_tree": git("rev-parse", "HEAD^{tree}"),
                "git_dirty": False,
            }
            evidence = base / "input"

            def put(path: str, data: bytes) -> None:
                target = evidence / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)

            proof = b"checked fixture export"
            wheel_buffer = io.BytesIO()
            with zipfile.ZipFile(wheel_buffer, "w") as wheel:
                wheel.writestr("number_compiler/kernels/proof.json", proof)
            wheel_bytes = wheel_buffer.getvalue()
            put("runs/p/native.whl", wheel_bytes)
            put("runs/p/pure.whl", wheel_bytes)
            put("runs/p/bounded/release-seal.json", b'{"artifacts":[]}')
            put("runs/q/proof.json", proof)
            wheel_records = {
                kind: {"path": f"{kind}.whl", "sha256": digest(wheel_bytes)}
                for kind in ("native", "pure")
            }
            export = {
                "name": "test",
                "package_path": "kernels/proof.json",
                "path": "proof.json",
                "sha256": digest(proof),
            }
            manifest = {
                "git_source_before": source,
                "git_source_after": source,
                "acceptance_verified": True,
                "outcome": "completed",
                "limits": {},
                "tool_versions": {},
                "command": [],
                "evidence_mode": "acceptance",
                "steps": [],
            }
            raw_manifest = dump(manifest)
            for receipt in ("p", "q"):
                put(f"runs/{receipt}/manifest.json", raw_manifest)
            p_artifacts = [
                {"path": path, "sha256": digest(data)}
                for path, data in (
                    ("native.whl", wheel_bytes),
                    ("pure.whl", wheel_bytes),
                    ("bounded/release-seal.json", b'{"artifacts":[]}'),
                )
            ]
            q_artifacts = [{"path": "proof.json", "sha256": digest(proof)}]
            origins = {}
            for name_, lane, data in (
                ("p", "python", {"wheels": wheel_records, "artifacts": p_artifacts}),
                ("q", "proofs", {"exports": [export], "artifacts": q_artifacts}),
            ):
                value = {
                    "schema": 1,
                    "lane": lane,
                    "run_directory": name_,
                    "manifest_sha256": digest(raw_manifest),
                    "source": source,
                    "validation": {"source": source, "scope": "full", **data},
                }
                raw = dump(value)
                put(f"lane-origins/{name_}.json", raw)
                origins[name_] = digest(raw)
            join = {
                **manifest,
                "steps": [
                    {
                        "name": "release-lane-join",
                        "outcome": "joined",
                        "source": source,
                        "python_receipt": "p",
                        "proof_receipt": "q",
                        "python_manifest_sha256": digest(raw_manifest),
                        "proof_manifest_sha256": digest(raw_manifest),
                        "python_wheels": wheel_records,
                        "proof_exports": [export],
                    }
                ],
            }
            raw_join = dump(join)
            put("runs/j/manifest.json", raw_join)
            pins = (digest(raw_join), origins["p"], origins["q"])
            joined = "runs/j/manifest.json"
            expected = verify(evidence, joined, *pins)
            destination = base / "pack"
            seal = pack(repo, evidence, destination, joined, pins)
            shutil.rmtree(evidence)
            restored = base / "restored"
            self.assertEqual(restore(repo, destination, restored, seal, pins), expected)
            self.assertEqual(verify(restored, joined, *pins), expected)
            index = destination / "index.json"
            index.chmod(0o600)
            index.write_bytes(b"{}")
            with self.assertRaises(ValueError):
                restore(repo, destination, base / "tampered", seal, pins)


if __name__ == "__main__":
    unittest.main()

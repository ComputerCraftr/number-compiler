from pathlib import Path

from devtools.checks.proof_source_policy import proof_source_violations


def test_rejects_retired_certificate_and_external_proof_inputs(tmp_path: Path) -> None:
    retired = tmp_path / "proofs/certificates"
    retired.mkdir(parents=True)
    source = tmp_path / "devtools/verification/check.py"
    source.parent.mkdir(parents=True)
    source.write_text('import zipfile\nzipfile.ZipFile("/tmp/proof.zip")\n')
    violations = proof_source_violations(tmp_path)
    assert len(violations) == 2
    retired.rmdir()
    source.write_text('from pathlib import Path\nPath("tracked.dat").read_bytes()\n')
    assert proof_source_violations(tmp_path) == ()
    source.write_text(
        'import urllib.request\nurllib.request.urlopen("https://example.com")\n'
    )
    assert len(proof_source_violations(tmp_path)) == 1


def test_indirect_readers_links_and_extensionless_scripts(tmp_path: Path) -> None:
    helpers = tmp_path / "devtools/helpers"
    helpers.mkdir(parents=True)
    tree = tmp_path / "proofs/new"
    tree.mkdir(parents=True)
    (helpers / "read.py").write_text("from zipfile import ZipFile as Input")
    (tree / "run").write_text('unzip "$INPUT"')
    (tree / "load.ML").write_text('val _ = File.read (Path.explode "/Users/a/input")')
    (tree / "outside").symlink_to(tmp_path / "missing", target_is_directory=True)
    (tree / "hidden.zip").write_bytes(b"")
    (tree / "reader.py").write_text("from shutil import unpack_archive as load")
    violations = proof_source_violations(tmp_path)
    assert {problem.split(":")[0] for problem in violations} == {
        "devtools/helpers/read.py",
        "proofs/new/run",
        "proofs/new/load.ML",
        "proofs/new/outside",
        "proofs/new/hidden.zip",
        "proofs/new/reader.py",
    }


def test_wheel_inspection_and_pairing_are_allowed(tmp_path: Path) -> None:
    checks = tmp_path / "devtools/checks"
    checks.mkdir(parents=True)
    (checks / "installed_distribution.py").write_text("import zipfile")
    (checks / "proof.ML").write_text("val pairs = ListPair.zip (xs, ys)")
    assert proof_source_violations(tmp_path) == ()

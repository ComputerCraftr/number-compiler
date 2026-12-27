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
    maintenance = tmp_path / "devtools/maintenance"
    maintenance.mkdir(parents=True)
    (maintenance / "functional_wheel_retirement.py").write_text("import zipfile")
    tests = tmp_path / "tests/repository"
    tests.mkdir(parents=True)
    (tests / "test_functional_wheel_retirement.py").write_text("import zipfile")
    (checks / "proof.ML").write_text("val pairs = ListPair.zip (xs, ys)")
    assert proof_source_violations(tmp_path) == ()


def test_hidden_fixture_reads_across_benchmarks_and_tests(tmp_path: Path) -> None:
    for parent in ("devtools/benchmarks", "tests"):
        source = tmp_path / parent / "example.py"
        source.parent.mkdir(parents=True)
        for code in (
            'open("/Users/someone/data").read()',
            'Path("../data").read_bytes()',
            'p = Path.home() / "Downloads"\ndef read(): return (p / "data").read_text()',
            'p = Path("~/data").expanduser()\np.open(mode="rb")',
            'open("C:/hidden/data", "r")',
        ):
            source.write_text(code)
            assert proof_source_violations(tmp_path) == (
                f"{parent}/example.py: external proof or fixture input",
            )
        source.write_text(
            'def output():\n    p = Path.home() / "scratch"\n    p.open("wb")\n'
            "def read(p): return p.read_text()\n"
            'print("/hidden/path")\nPath("tracked.txt").read_bytes()\n'
            'open(args.trace, "r")\n'
        )
        assert proof_source_violations(tmp_path) == ()
        link = source.parent / "unknown"
        link.symlink_to(tmp_path / "missing")
        assert len(proof_source_violations(tmp_path)) == 1
        link.unlink()


def test_python_inputs_follow_calls_and_import_aliases(tmp_path: Path) -> None:
    source = tmp_path / "devtools/verification/reader.py"
    source.parent.mkdir(parents=True)
    source.write_text(
        "# import zipfile and curl /tmp/input.zip\n"
        'diagnostic = "from urllib.request import urlopen"\n'
        'Path("tracked.txt").read_text()\n'
    )
    assert proof_source_violations(tmp_path) == ()
    for code in (
        'from pathlib import Path as P\nroot = P.home()\n(root / "data").read_bytes()',
        'from io import open as read\nread(file="/home/old/trace")',
        'import os as system\nopen(system.environ["EXTERNAL_INPUT"])',
        'from subprocess import run as invoke\ninvoke(["curl", url])',
        "import builtins as tools\ntools.__import__(module)",
        "from shutil import unpack_archive as expand",
    ):
        source.write_text(code)
        assert len(proof_source_violations(tmp_path)) == 1

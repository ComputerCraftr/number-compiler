"""The compiler wrapper captures the nonce from its own compiler process."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from tests.support.native_cpp import compile_cpp, require_clangxx


def test_wrapper_captures_real_clang_and_fresh_nonce(tmp_path: Path) -> None:
    compiler = require_clangxx()
    root = Path(__file__).resolve().parents[2]
    wrapper = root / "devtools/clang_carry_compiler.py"
    source = tmp_path / "reflected_multiply_engine.cpp"
    shutil.copyfile(Path(__file__).with_name("clang_capture_fixture.cpp"), source)
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", source.name], check=True)
    environment = {
        **os.environ,
        "NC_CAPTURE_CXX": str(Path(compiler).resolve()),
        "NC_CAPTURE_DIR": str(tmp_path),
        "NC_CAPTURE_SOURCE_ROOT": str(tmp_path),
        "NC_CAPTURE_NONCE": "fixture-nonce",
    }
    obj = tmp_path / "reflected_multiply_engine.o"
    compile_cpp(
        source,
        obj,
        compiler=str(wrapper),
        flags=("-c",),
        env=environment,
        cwd=tmp_path,
        timeout=20,
    )
    captures = list(tmp_path.glob("clang-carry-*.json"))
    assert len(captures) == 1
    capture = json.loads(captures[0].read_text())
    assert capture["invocation_nonce"] == "fixture-nonce"
    assert (
        capture["input_policy"]["scope"]
        == "captured-ast-direct-io-and-preprocessor-dependencies"
    )
    assert capture["input_policy"]["nodes"] > 0
    assert capture["input_policy"]["trusted_system_roots"]
    assert capture["relative_cell_ast"]["name"] == "relative_cell"
    assert capture["dense_wave_ast"]["name"] == "dense_wave"
    assert any(
        Path(item["path"]) == source.resolve() for item in capture["dependencies"]
    )
    for name in ("_reflected_multiply", "_reverse_quotients"):
        subprocess.run(
            [
                str(wrapper),
                "-dynamiclib" if sys.platform == "darwin" else "-shared",
                str(obj),
                "-o",
                str(tmp_path / f"{name}.abi.so"),
            ],
            check=True,
            env=environment,
            timeout=20,
        )
    links = [
        json.loads(path.read_text())
        for path in tmp_path.glob("clang-carry-link-*.json")
    ]
    assert len(links) == 2
    assert all(link["object_sha256"] == capture["object_sha256"] for link in links)
    assert all(link["invocation_nonce"] == "fixture-nonce" for link in links)


@pytest.mark.parametrize(
    "kind", ("benign", "file", "stream", "network", "include", "untracked")
)
def test_capture_policy_uses_clang_ast_and_actual_dependencies(
    tmp_path: Path, kind: str
) -> None:
    compiler = require_clangxx()
    wrapper = Path(__file__).resolve().parents[2] / "devtools/clang_carry_compiler.py"
    project = tmp_path / "project"
    project.mkdir()
    source = project / "reflected_multiply_engine.cpp"
    if kind == "benign":
        body = (
            '// fopen("hidden") and socket() are comments\n'
            'int relative_cell(int n) { const char *s = "fopen socket"; return n + (s[0] == 0); }\n'
        )
    elif kind == "file":
        body = (
            'extern "C" void *fopen(const char *, const char *);\n'
            'int relative_cell(int n) { return fopen("/tmp/input", "r") ? n : 0; }\n'
        )
    elif kind == "stream":
        body = (
            "#include <fstream>\n"
            'int relative_cell(int n) { std::ifstream f("/tmp/input"); return f.good() ? n : 0; }\n'
        )
    elif kind == "network":
        body = (
            'extern "C" int socket(int, int, int);\n'
            "int relative_cell(int n) { return socket(1, 1, 0) + n; }\n"
        )
    elif kind == "untracked":
        (project / "untracked.hpp").write_text("constexpr int external_value = 7;\n")
        body = '#include "untracked.hpp"\nint relative_cell(int n) { return n + external_value; }\n'
    else:
        (tmp_path / "outside.hpp").write_text("constexpr int external_value = 7;\n")
        body = '#include "../outside.hpp"\nint relative_cell(int n) { return n + external_value; }\n'
    source.write_text(body + "int dense_wave(int n) { return n; }\n")
    subprocess.run(["git", "init", "-q", str(project)], check=True)
    subprocess.run(["git", "-C", str(project), "add", source.name], check=True)
    environment = {
        **os.environ,
        "NC_CAPTURE_CXX": str(Path(compiler).resolve()),
        "NC_CAPTURE_DIR": str(tmp_path),
        "NC_CAPTURE_NONCE": "native-policy-control",
        "NC_CAPTURE_SOURCE_ROOT": str(project),
    }
    output = tmp_path / "test.o"
    if kind == "benign":
        compile_cpp(
            source,
            output,
            compiler=str(wrapper),
            flags=("-c",),
            cwd=project,
            env=environment,
            timeout=20,
        )
        assert output.is_file()
    else:
        with pytest.raises(subprocess.CalledProcessError):
            compile_cpp(
                source,
                output,
                compiler=str(wrapper),
                flags=("-c",),
                cwd=project,
                env=environment,
                timeout=20,
            )
        assert not output.exists()


def test_capture_policy_enforces_ast_budget(tmp_path: Path) -> None:
    from devtools.clang_carry_compiler import check_captured_native_inputs

    with pytest.raises(ValueError, match="AST budget"):
        check_captured_native_inputs(
            ({"inner": [{"kind": "IntegerLiteral"}]},), [], tmp_path, (), max_nodes=1
        )


def test_capture_checks_tracked_staging_against_source(tmp_path: Path) -> None:
    from devtools.clang_carry_compiler import require_tracked_capture_sources

    source, stage = tmp_path / "source", tmp_path / "stage"
    source.mkdir()
    stage.mkdir()
    subprocess.run(["git", "init", "-q", str(source)], check=True)
    (source / "input.hpp").write_text("constexpr int a = 1;\n")
    (stage / "input.hpp").write_text("constexpr int a = 1;\n")
    subprocess.run(["git", "-C", str(source), "add", "input.hpp"], check=True)
    dependencies = [{"path": str((stage / "input.hpp").resolve()), "sha256": "unused"}]
    require_tracked_capture_sources(stage.resolve(), source.resolve(), dependencies)
    (stage / "input.hpp").write_text("constexpr int a = 2;\n")
    with pytest.raises(ValueError, match="staging differs"):
        require_tracked_capture_sources(stage.resolve(), source.resolve(), dependencies)

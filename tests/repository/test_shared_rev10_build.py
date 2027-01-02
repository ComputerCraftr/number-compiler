"""Shared reflected multiply object is complete and isolated before extension workers run."""

from importlib import import_module
from pathlib import Path
from runpy import run_path
from threading import Lock
from typing import Protocol, cast

import pytest

setuptools = import_module("setuptools")
build_ext = import_module("setuptools.command.build_ext").build_ext


class Extension(Protocol):
    name: str
    sources: list[str]
    depends: list[str]
    extra_objects: list[str]
    include_dirs: list[str]
    undef_macros: list[str]
    define_macros: list[tuple[str, str | None]]
    extra_compile_args: list[str]


class FakeCompiler:
    compiler_type = "unix"
    compiler_so = ["cc", "-fPIC"]
    compiler_so_cxx = ["c++", "-fPIC"]

    def __init__(self) -> None:
        self.calls: list[dict[str, object]] = []

    def set_executable(self, name: str, value: list[str]) -> None:
        setattr(self, name, value)

    def compile(self, sources: list[str], **kwargs: object) -> list[str]:
        self.calls.append({"sources": sources, **kwargs})
        output = Path(str(kwargs["output_dir"])) / "reflected_multiply_engine.o"
        output.write_bytes(b"complete shared object")
        return [str(output)]


class Builder(Protocol):
    extensions: list[Extension]
    compiler: FakeCompiler
    build_temp: str
    parallel: int
    debug: bool

    def build_extensions(self) -> None: ...


def _builder(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Builder:
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_NATIVE_REVERSE", "1")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY", "1")

    def capture_setup(**_kwargs: object) -> None:
        pass

    monkeypatch.setattr(setuptools, "setup", capture_setup)
    package = run_path("setup.py")
    command = cast(Builder, package["NativeBuildExt"](setuptools.Distribution()))
    command.extensions = [
        extension
        for extension in package["extensions"]
        if extension.name.endswith(("._reverse_quotients", "._reflected_multiply"))
    ]
    assert len(command.extensions) == 2
    command.compiler = FakeCompiler()
    command.build_temp = str(tmp_path / "build-temp")
    command.parallel = 2
    command.debug = True
    return command


def test_shared_pic_precedes_workers_and_preserves_compile_inputs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    command = _builder(monkeypatch, tmp_path)
    original = command.extensions
    for index, extension in enumerate(original):
        extension.extra_objects = [f"archive-{index}.a"]
        extension.include_dirs = ["include-fixture"]
        extension.undef_macros = ["LEGACY_FIXTURE"]
        extension.extra_compile_args = ["-fvisibility=hidden"]
    expected_dependencies = set(original[0].depends) | set(original[1].depends)
    seen: list[tuple[str, str, str]] = []
    lock = Lock()

    def worker_build(worker: Builder) -> None:
        extension = worker.extensions[0]
        assert all(
            not path.endswith("/reflected_multiply_engine.cpp")
            for path in extension.sources
        )
        assert any(
            path.endswith("/reflected_multiply_engine.cpp")
            for path in extension.depends
        )
        assert expected_dependencies <= set(extension.depends)
        object_path = Path(extension.extra_objects[0])
        assert len(extension.extra_objects) == 2
        assert extension.extra_objects[1].startswith("archive-")
        assert object_path.read_bytes() == b"complete shared object"
        assert object_path.stat().st_mode & 0o222 == 0
        with lock:
            seen.append((extension.name, worker.build_temp, str(object_path)))

    monkeypatch.setattr(build_ext, "build_extensions", worker_build)
    command.build_extensions()
    assert command.extensions is original
    assert len(command.compiler.calls) == 1
    call = command.compiler.calls[0]
    sources = cast(list[str], call["sources"])
    dependencies = cast(list[str], call["depends"])
    assert isinstance(sources, list)
    assert len(sources) == 1 and sources[0].endswith("/reflected_multiply_engine.cpp")
    assert isinstance(dependencies, list)
    assert set(dependencies) == expected_dependencies
    assert call["macros"] == [("PY_SSIZE_T_CLEAN", None), ("LEGACY_FIXTURE",)]
    assert call["include_dirs"] == original[0].include_dirs
    assert Path(str(call["output_dir"])).is_relative_to(tmp_path / "build-temp")
    assert call["debug"] is True
    assert call["extra_postargs"] == ["-fvisibility=hidden", "-fPIC"]
    assert "-std=c++20" in command.compiler.compiler_so_cxx
    assert len(seen) == 2 and len({row[1] for row in seen}) == 2
    assert len({row[2] for row in seen}) == 1
    assert not Path(seen[0][2]).exists()
    assert all(
        any(path.endswith("/reflected_multiply_engine.cpp") for path in ext.sources)
        for ext in original
    )


def test_mismatched_compile_contract_never_shares(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    command = _builder(monkeypatch, tmp_path)
    command.extensions[1].define_macros.append(("DISTINCT_FEATURE", "1"))
    seen: list[bool] = []

    def worker_build(worker: Builder) -> None:
        seen.append(
            any(
                path.endswith("/reflected_multiply_engine.cpp")
                for path in worker.extensions[0].sources
            )
        )

    monkeypatch.setattr(build_ext, "build_extensions", worker_build)
    command.build_extensions()
    assert seen == [True, True]
    assert command.compiler.calls == []


def test_failed_shared_compile_never_starts_workers(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    command = _builder(monkeypatch, tmp_path)
    original = command.extensions
    workers: list[object] = []

    def record_worker(worker: Builder) -> None:
        workers.append(worker)

    monkeypatch.setattr(build_ext, "build_extensions", record_worker)

    def fail_compile(*_args: object, **_kwargs: object) -> list[str]:
        raise RuntimeError("compile failed")

    monkeypatch.setattr(command.compiler, "compile", fail_compile)
    with pytest.raises(RuntimeError, match="compile failed"):
        command.build_extensions()
    assert not workers and command.extensions is original
    assert list((tmp_path / "build-temp").iterdir()) == []


def test_serial_build_shares_and_restores_on_link_failure(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    command = _builder(monkeypatch, tmp_path)
    original = command.extensions
    command.parallel = 1

    def fail_link(worker: Builder) -> None:
        assert len(worker.extensions) == 2
        assert (
            worker.extensions[0].extra_objects[-1]
            == worker.extensions[1].extra_objects[-1]
        )
        assert Path(worker.extensions[0].extra_objects[-1]).is_file()
        raise RuntimeError("link failed")

    monkeypatch.setattr(build_ext, "build_extensions", fail_link)
    with pytest.raises(RuntimeError, match="link failed"):
        command.build_extensions()
    assert command.extensions is original
    assert len(command.compiler.calls) == 1
    assert list((tmp_path / "build-temp").iterdir()) == []


def test_msvc_is_limited_to_portable_tile(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    command = _builder(monkeypatch, tmp_path)
    command.compiler.compiler_type = "msvc"
    with pytest.raises(RuntimeError, match="unsupported MSVC"):
        command.build_extensions()
    command.extensions = command.extensions[:1]
    command.extensions[0].name = "number_compiler.kernels._power_quotient_tile"
    command.extensions[0].sources = ["init.c", "kernel.cpp"]
    observed: list[str] = []

    def capture(builder: Builder) -> None:
        extension = builder.extensions[0]
        assert extension.sources == ["kernel.cpp"]
        assert extension.extra_objects
        observed.extend(extension.extra_compile_args)

    monkeypatch.setattr(build_ext, "build_extensions", capture)
    command.build_extensions()
    assert command.compiler.calls[0]["sources"] == ["init.c"]
    assert command.compiler.calls[0]["extra_postargs"] == ["/std:c17"]
    assert observed == ["/std:c++20"]
    assert "-fPIC" not in observed

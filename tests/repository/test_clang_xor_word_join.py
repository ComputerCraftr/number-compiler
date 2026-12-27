"""The XOR join rejects changes to source, AST, argv and linked artifacts."""

import copy
import hashlib
import json
import os
import subprocess
from pathlib import Path
from typing import Any

import pytest

from devtools.clang_carry_compiler import select_xor_declaration
from devtools.verification import clang_xor_word_join as join
from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row
from tests.support.native_cpp import clang_ast, require_clangxx, xor_source_constructors

_SOURCE = "src/number_compiler/kernels/native_reverse/bindings.cpp"
_HEADER = "src/number_compiler/kernels/native_reverse/octal_word_action.hpp"
_QUERY = "src/number_compiler/kernels/native_reverse/xor_rational_query.hpp"


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def test_xor_binding_join_rejects_tampering(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    root = Path(__file__).resolve().parents[2]
    compiler = Path(require_clangxx()).resolve()
    tree = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    commit = "a" * 40
    obj = tmp_path / "bindings.o"
    obj.write_bytes(b"binding-object")
    output = tmp_path / "_reverse_quotients.test.so"
    wheel = tmp_path / "test.whl"
    wheel.write_bytes(b"wheel")
    member = "number_compiler/kernels/" + output.name
    linked = b"linked-native-module"
    args = [
        str(compiler),
        "-std=c++20",
        "-DNDEBUG",
        "-DPY_SSIZE_T_CLEAN",
        "-c",
        _SOURCE,
        "-o",
        str(obj),
    ]
    link_args = [str(compiler), str(obj), "-o", str(output)]
    environment = {
        key: os.environ.get(key)
        for key in (
            "SDKROOT",
            "MACOSX_DEPLOYMENT_TARGET",
            "DEVELOPER_DIR",
            "CPATH",
            "CPLUS_INCLUDE_PATH",
            "COMPILER_PATH",
            "ARCHFLAGS",
        )
    }
    issue_stream = subprocess.run(
        [
            str(compiler),
            "-std=c++20",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=xor_rational_query::issue",
            _QUERY,
        ],
        cwd=root,
        check=True,
        capture_output=True,
    ).stdout
    entry = {
        name: select_xor_declaration(issue_stream, "FunctionDecl", name)
        for name in ("issue", "issue_root")
    }
    for name in ("max_band", "max_whole", "max_lower"):
        entry[name] = clang_ast(f"xor_rational_query::{name}", source=_QUERY, cwd=root)
    entry["set_whole"] = clang_ast(
        "xor_rational_query::Source::set_whole", source=_QUERY, cwd=root
    )
    entry.update(xor_source_constructors(root, _QUERY))
    record: dict[str, Any] = {
        "schema": 1,
        "invocation_nonce": "nonce",
        "cwd": str(root),
        "argv": args,
        "environment": environment,
        "compiler": str(compiler),
        "compiler_sha256": _sha(compiler.read_bytes()),
        "version": subprocess.run(
            [str(compiler), "--version"], check=True, stdout=subprocess.PIPE
        ).stdout.decode(),
        "target": "test-target",
        "predefined_macros": "\n".join(
            (
                "#define __CHAR_BIT__ 8",
                "#define __INT_MAX__ 2147483647",
                "#define __SIZEOF_INT__ 4",
                "#define __SIZEOF_LONG__ 8",
                "#define __SIZEOF_LONG_LONG__ 8",
            )
        ),
        "xor_one_row_ast": tree,
        "xor_caller_ast": clang_ast("octal_word", source=_HEADER, cwd=root),
        "xor_entry_ast": entry,
        "xor_seam_ast": {
            "issue": clang_ast(
                "xor_rational_query::issue_source", source=_QUERY, cwd=root
            ),
            "band": clang_ast(
                "xor_rational_query::Source::band", source=_QUERY, cwd=root
            ),
        },
        "object": str(obj),
        "object_sha256": _sha(obj.read_bytes()),
        "dependencies": [
            {"path": str(root / p), "sha256": _sha((root / p).read_bytes())}
            for p in (_SOURCE, _HEADER, _QUERY)
        ],
    }
    link = {
        "schema": 1,
        "invocation_nonce": "nonce",
        "cwd": str(root),
        "argv": link_args,
        "compiler_sha256": record["compiler_sha256"],
        "xor_binding_object": str(obj),
        "xor_binding_object_sha256": record["object_sha256"],
        "xor_compile_argv_sha256": _sha(
            json.dumps(args, separators=(",", ":")).encode()
        ),
        "output": str(output),
        "output_sha256": _sha(linked),
    }

    def git(_repo: Path, *command: str) -> bytes:
        if command[0] == "status":
            return b""
        if command[0] == "rev-parse":
            return (commit if command[1] == "HEAD" else "b" * 40).encode()
        if command[0] == "show":
            return (root / command[1].split(":", 1)[1]).read_bytes()
        raise AssertionError(command)

    monkeypatch.setattr(join, "git_source_bytes", git)

    def wheel_members(_path: Path) -> dict[str, bytes]:
        return {member: linked}

    monkeypatch.setattr(join, "wheel_package_bytes", wheel_members)

    def verify(
        value: dict[str, Any], links: list[dict[str, Any]], *, engine_root: Path = root
    ) -> dict[str, Any]:
        return join.verify_xor_binding_capture(
            value,
            links,
            root,
            commit,
            "nonce",
            wheel,
            record["compiler_sha256"],
            "test-target",
            expected_wheel_sha256=_sha(wheel.read_bytes()),
            engine_capture={
                "cwd": str(engine_root),
                "environment": environment,
                "invocation_nonce": "nonce",
                "compiler_sha256": record["compiler_sha256"],
            },
        )

    binding = verify(record, [link])
    assert binding["wheel_member"] == member
    assert binding["entry_ast"] == entry
    bad_abi = copy.deepcopy(record)
    bad_abi["predefined_macros"] = bad_abi["predefined_macros"].replace(
        "#define __INT_MAX__ 2147483647", "#define __INT_MAX__ 32767"
    )
    with pytest.raises(ValueError, match="integer ABI"):
        verify(bad_abi, [link])
    missing_entry = copy.deepcopy(record)
    del missing_entry["xor_entry_ast"]
    with pytest.raises(ValueError, match="entry typed AST"):
        verify(missing_entry, [link])
    bad_entry = copy.deepcopy(record)
    bad_entry["xor_entry_ast"]["max_band"]["inner"][0]["inner"][0]["value"] = "25"
    with pytest.raises(ValueError, match="constant changed"):
        verify(bad_entry, [link])
    missing_caller = copy.deepcopy(record)
    del missing_caller["xor_caller_ast"]
    with pytest.raises(ValueError, match="caller typed AST"):
        verify(missing_caller, [link])
    missing_seam = copy.deepcopy(record)
    del missing_seam["xor_seam_ast"]
    with pytest.raises(ValueError, match="seam typed AST"):
        verify(missing_seam, [link])
    modified_seam = copy.deepcopy(record)
    body = modified_seam["xor_seam_ast"]["issue"]["inner"][-1]["inner"]
    body[12]["inner"][2]["inner"][4]["inner"][0]["opcode"] = "=="
    with pytest.raises(ValueError, match="comparison"):
        verify(modified_seam, [link])
    modified = copy.deepcopy(record)
    modified["environment"]["SDKROOT"] = "/wrong/sdk"
    with pytest.raises(ValueError, match="environment changed"):
        verify(modified, [link])
    modified = copy.deepcopy(record)
    modified["argv"].append("-fwrapv")
    with pytest.raises(ValueError, match="link provenance"):
        verify(modified, [link])
    modified = copy.deepcopy(record)
    modified["dependencies"][1]["sha256"] = "0" * 64
    with pytest.raises(ValueError, match="dependency changed"):
        verify(modified, [link])
    modified = copy.deepcopy(record)
    modified["xor_one_row_ast"]["inner"][-1]["inner"][1]["inner"][0]["inner"][0][
        "opcode"
    ] = "|"
    with pytest.raises(ValueError):
        verify(modified, [link])
    modified_link = dict(link, xor_binding_object_sha256="0" * 64)
    with pytest.raises(ValueError, match="link provenance"):
        verify(record, [modified_link])

    scratch = (tmp_path / "retired-build").resolve()
    scratch.mkdir()
    scratch.rmdir()
    retired_obj = scratch / "build/bindings.o"
    retired_output = scratch / output.name
    for source in (_SOURCE, str(scratch / _SOURCE)):
        retired = copy.deepcopy(record)
        retired["cwd"] = str(scratch)
        retired["object"] = str(retired_obj)
        retired["argv"] = [
            str(compiler),
            "-std=c++20",
            "-DNDEBUG",
            "-DPY_SSIZE_T_CLEAN",
            "-c",
            source,
            "-o",
            str(retired_obj),
        ]
        for item, path in zip(
            retired["dependencies"], (_SOURCE, _HEADER, _QUERY), strict=True
        ):
            item["path"] = str(scratch / path)
        for seam_ast in retired["xor_seam_ast"].values():
            seam_ast["loc"]["file"] = str(scratch / _QUERY)
        retired["xor_one_row_ast"]["loc"]["file"] = str(scratch / _HEADER)
        retired["xor_one_row_ast"]["loc"]["includedFrom"] = {
            "file": str(scratch / _SOURCE)
        }
        retired_link = dict(
            link,
            cwd=str(scratch),
            argv=[str(compiler), str(retired_obj), "-o", str(retired_output)],
            xor_binding_object=str(retired_obj),
            xor_compile_argv_sha256=_sha(
                json.dumps(retired["argv"], separators=(",", ":")).encode()
            ),
            output=str(retired_output),
        )
        result = verify(retired, [retired_link], engine_root=scratch)
        assert result["ast"]["loc"]["file"] == _HEADER
        assert result["ast"]["loc"]["includedFrom"]["file"] == _SOURCE
        bad = dict(retired_link, xor_binding_object_sha256="0" * 64)
        with pytest.raises(ValueError, match="link provenance"):
            verify(retired, [bad], engine_root=scratch)
        with pytest.raises(ValueError, match="source root mismatch"):
            verify(retired, [retired_link], engine_root=root)
        external = copy.deepcopy(retired)
        external["dependencies"].append(
            {"path": str(tmp_path / "gone-external.h"), "sha256": "0" * 64}
        )
        with pytest.raises(FileNotFoundError):
            verify(external, [retired_link], engine_root=scratch)


def test_emitted_xor_theory_requires_exact_authenticated_bytes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.verification import clang_xor_word_hol as hol

    root = Path(__file__).resolve().parents[2]
    tree = clang_ast("octal_word::one_row", source=_HEADER, cwd=root)
    template = (root / hol.XOR_TEMPLATE).read_text()
    theory = hol.render_octal_word_theory(template, tree)
    digits, outlet = elaborate_octal_one_row(tree)
    wheel = tmp_path / "test.whl"
    wheel.write_bytes(b"wheel")
    member = "number_compiler/kernels/_reverse_quotients.test.so"
    linked = b"linked"
    commit = "a" * 40
    xor = {
        "schema": 1,
        "source_commit": commit,
        "source_tree": "b" * 40,
        "wheel_sha256": _sha(wheel.read_bytes()),
        "wheel_member": member,
        "wheel_member_sha256": _sha(linked),
        "ast": tree,
        "hol_digits": digits,
        "hol_outlet": outlet,
        "theory_sha256": _sha(theory.encode()),
    }
    proposal: dict[str, Any] = {
        "source_commit": commit,
        "source_tree": "b" * 40,
        "wheel_sha256": _sha(wheel.read_bytes()),
        "xor_binding": xor,
    }
    seal = _sha(json.dumps(proposal, sort_keys=True, separators=(",", ":")).encode())

    def verify_outer(
        value: dict[str, Any], _repo: Path, _wheel: Path, *, expected_sha256: str
    ) -> None:
        if (
            _sha(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
            != expected_sha256
        ):
            raise ValueError("portable join digest mismatch")

    def git(_repo: Path, *command: str) -> bytes:
        if command[0] == "status":
            return b""
        if command[0] == "rev-parse":
            return commit.encode()
        if command[0] == "show":
            return (root / command[1].split(":", 1)[1]).read_bytes()
        raise AssertionError(command)

    monkeypatch.setattr(hol, "verify_portable", verify_outer)
    monkeypatch.setattr(hol, "git_source_bytes", git)

    def wheel_members(_path: Path) -> dict[str, bytes]:
        return {member: linked}

    monkeypatch.setattr(hol, "wheel_package_bytes", wheel_members)
    emitted = tmp_path / "XOR_Imported_Word_Row.thy"
    emitted.write_text(theory)
    assert hol.verify_emitted_octal_word_theory(
        proposal, root, wheel, emitted, expected_sha256=seal
    ) == _sha(theory.encode())
    emitted.write_text(theory + "\n")
    with pytest.raises(ValueError, match="differs from authenticated capture"):
        hol.verify_emitted_octal_word_theory(
            proposal, root, wheel, emitted, expected_sha256=seal
        )
    emitted.write_text(theory)
    altered = copy.deepcopy(proposal)
    altered["xor_binding"]["hol_outlet"] = "0"
    altered_seal = _sha(
        json.dumps(altered, sort_keys=True, separators=(",", ":")).encode()
    )
    with pytest.raises(ValueError, match="AST elaboration changed"):
        hol.verify_emitted_octal_word_theory(
            altered, root, wheel, emitted, expected_sha256=altered_seal
        )
    with pytest.raises(ValueError, match="join digest mismatch"):
        hol.verify_emitted_octal_word_theory(
            proposal, root, wheel, emitted, expected_sha256="0" * 64
        )

"""A captured engine object must occur in both real wheel link records."""

import copy
import hashlib
from pathlib import Path
from typing import Any

import pytest

from devtools.verification import clang_carry_link
from tests.repository.test_installed_contents import fixture_wheel_bytes


def test_shared_engine_link_binding_rejects_mismatches(tmp_path: Path) -> None:
    obj = (tmp_path / "reflected_multiply_engine.o").resolve()
    obj_digest = hashlib.sha256(b"engine").hexdigest()
    compile_record: dict[str, Any] = {
        "invocation_nonce": "fresh",
        "cwd": str(tmp_path.resolve()),
        "argv": ["compiler", "-c", "source.cpp", "-o", str(obj)],
        "object": str(obj),
        "object_sha256": obj_digest,
        "compiler_sha256": "compiler-digest",
    }
    members: dict[str, bytes] = {}
    links: list[dict[str, Any]] = []
    for name in ("_reflected_multiply", "_reverse_quotients"):
        output = str((tmp_path / f"{name}.abi.so").resolve())
        binary = name.encode()
        members["number_compiler/kernels/" + Path(output).name] = binary
        links.append(
            {
                "schema": 1,
                "invocation_nonce": "fresh",
                "cwd": str(tmp_path.resolve()),
                "argv": ["compiler", "-bundle", str(obj), "-o", output],
                "object": str(obj),
                "object_sha256": obj_digest,
                "compiler_sha256": "compiler-digest",
                "output": output,
                "output_sha256": hashlib.sha256(binary).hexdigest(),
            }
        )
    wheel = tmp_path / "x.whl"
    wheel.write_bytes(fixture_wheel_bytes(members))
    result = clang_carry_link.verify_engine_links(compile_record, links, wheel, "fresh")
    assert result["engine_object_sha256"] == obj_digest
    clang_carry_link.verify_portable_engine_links(result, wheel)
    variants: list[list[dict[str, Any]]] = []
    changed = copy.deepcopy(links)
    changed[0]["object_sha256"] = "0" * 64
    variants.append(changed)
    changed = copy.deepcopy(links)
    changed[0]["argv"].extend(["-arch", "x86_64"])
    variants.append(changed)
    changed = copy.deepcopy(links)
    changed[0]["output_sha256"] = "0" * 64
    variants.append(changed)
    changed = copy.deepcopy(links)
    changed[0]["invocation_nonce"] = "other"
    variants.append(changed)
    variants.append([links[0], links[0]])
    for value in variants:
        with pytest.raises(ValueError):
            clang_carry_link.verify_engine_links(compile_record, value, wheel, "fresh")
    members[next(iter(members))] = b"changed wheel member"
    wheel.write_bytes(fixture_wheel_bytes(members))
    with pytest.raises(ValueError, match="wheel member"):
        clang_carry_link.verify_engine_links(compile_record, links, wheel, "fresh")
    with pytest.raises(ValueError, match="wheel member"):
        clang_carry_link.verify_portable_engine_links(result, wheel)

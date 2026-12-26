"""Check the compiled engine object's actual two native wheel links.

The caller must authenticate the fresh capture records and wheel build. This
evidence does not prove C++ semantics, call-site reachability, or HOL refinement.
"""

import hashlib
from pathlib import Path
from typing import Any, cast

from devtools.checks.installed_distribution import wheel_package_bytes

_NAMES = ("_reflected_multiply", "_reverse_quotients")


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _abi_options(args: list[str]) -> tuple[str, ...]:
    result: list[str] = []
    index = 0
    while index < len(args):
        item = args[index]
        if item in ("-arch", "-target", "--target", "-isysroot"):
            if index + 1 >= len(args):
                raise ValueError("missing ABI option argument")
            result.extend((item, args[index + 1]))
            index += 1
        elif item.startswith(("--target=", "-mmacosx-version-min=")):
            result.append(item)
        index += 1
    return tuple(result)


def verify_engine_links(
    compile_record: dict[str, Any], links: list[dict[str, Any]], wheel: Path, nonce: str
) -> dict[str, object]:
    """Bind one captured object to both link outputs and their wheel members."""
    if len(links) != 2 or compile_record.get("invocation_nonce") != nonce or not nonce:
        raise ValueError("wrong capture nonce or link count")
    obj = compile_record["object"]
    obj_digest = compile_record["object_sha256"]
    compile_args: list[str] = compile_record["argv"]
    compile_cwd = Path(compile_record["cwd"])
    output_index = (
        compile_args.index("-o") + 1
        if compile_args.count("-o") == 1
        else len(compile_args)
    )
    if (
        output_index >= len(compile_args)
        or str((compile_cwd / compile_args[output_index]).resolve(strict=False)) != obj
        or Path(obj).name != "reflected_multiply_engine.o"
    ):
        raise ValueError("compile object mismatch")
    compile_abi = _abi_options(compile_args)
    members = wheel_package_bytes(wheel)
    results: dict[str, str] = {}
    for link in links:
        if link.get("schema") != 1 or link.get("invocation_nonce") != nonce:
            raise ValueError("link capture nonce mismatch")
        args: list[str] = link["argv"]
        cwd = Path(link["cwd"])
        inputs = [
            str((cwd / arg).resolve(strict=False))
            for arg in args
            if Path(arg).name == "reflected_multiply_engine.o"
        ]
        output_index = args.index("-o") + 1 if args.count("-o") == 1 else len(args)
        if (
            not args
            or args[0] != compile_args[0]
            or link.get("compiler_sha256") != compile_record.get("compiler_sha256")
            or inputs != [obj]
            or output_index >= len(args)
            or str((cwd / args[output_index]).resolve(strict=False)) != link["output"]
            or link.get("object") != obj
            or link.get("object_sha256") != obj_digest
            or _abi_options(args) != compile_abi
        ):
            raise ValueError("link object or ABI mismatch")
        output_name = Path(link["output"]).name
        matching = [name for name in _NAMES if output_name.startswith(name + ".")]
        if (
            len(matching) != 1
            or matching[0] in results
            or not output_name.endswith(".so")
        ):
            raise ValueError("unexpected or duplicate native link output")
        wheel_name = "number_compiler/kernels/" + output_name
        if (
            wheel_name not in members
            or _digest(members[wheel_name]) != link["output_sha256"]
        ):
            raise ValueError("linked output does not match wheel member")
        results[matching[0]] = link["output_sha256"]
    if set(results) != set(_NAMES):
        raise ValueError("missing native link output")
    return {
        "engine_object_sha256": obj_digest,
        "abi_options_sha256": _digest(repr(compile_abi).encode()),
        "linked_members": results,
    }


def verify_portable_engine_links(projection: dict[str, Any], wheel: Path) -> None:
    """Recheck linked wheel members from an independently sealed projection."""
    raw: object = projection.get("linked_members")
    if not isinstance(raw, dict):
        raise ValueError("invalid linked member projection")
    values = cast(dict[object, object], raw)
    if not all(isinstance(key, str) for key in values) or set(values) != set(_NAMES):
        raise ValueError("invalid linked member projection")
    linked = cast(dict[str, object], values)
    members = wheel_package_bytes(wheel)
    for name in _NAMES:
        prefix = "number_compiler/kernels/" + name + "."
        matches = [
            value
            for path, value in members.items()
            if path.startswith(prefix) and path.endswith(".so")
        ]
        if len(matches) != 1 or _digest(matches[0]) != linked[name]:
            raise ValueError("portable linked wheel member mismatch")
    for key in ("engine_object_sha256", "abi_options_sha256"):
        value = projection.get(key)
        if (
            not isinstance(value, str)
            or len(value) != 64
            or any(c not in "0123456789abcdef" for c in value)
        ):
            raise ValueError("invalid portable link digest")

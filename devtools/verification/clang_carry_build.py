"""Run a native package build and join its fresh carry capture to the wheel.

Run under the repository's process guard. This scoped diagnostic is not a
release acceptance and does not certify the Clang frontend or C++ semantics.
"""

import argparse
import hashlib
import json
import os
import secrets
import shlex
import shutil
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path

from devtools.checks.durable_receipts import (
    contains_volatile_reference,
    require_durable_receipt_root,
)
from devtools.runs import run_reported
from devtools.verification.clang_carry_join import portable_capture
from devtools.verification.clang_carry_link import verify_engine_links
from devtools.verification.clang_xor_caller_hol import (
    XOR_CALLER_TEMPLATE,
    render_xor_caller_theory,
)
from devtools.verification.clang_xor_source_hol import (
    XOR_WHOLE_TEMPLATE,
    render_xor_whole_theory,
)
from devtools.verification.clang_xor_word_hol import render_octal_word_theory
from devtools.verification.clang_xor_word_join import verify_xor_binding_capture


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--compiler-sha256", required=True)
    parser.add_argument("--target", required=True)
    parser.add_argument("--include-xor", action="store_true")
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    output = require_durable_receipt_root(args.output, source)
    output.mkdir(mode=0o700, parents=False, exist_ok=False)
    wrapper = (Path(__file__).resolve().parents[1] / "clang_carry_compiler.py").resolve(
        strict=True
    )
    compiler = args.compiler.resolve(strict=True)
    wrapper_sha256 = hashlib.sha256(wrapper.read_bytes()).hexdigest()
    if hashlib.sha256(compiler.read_bytes()).hexdigest() != args.compiler_sha256:
        raise ValueError("compiler digest mismatch")
    head = subprocess.run(
        ["git", "-C", str(source), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    status = subprocess.run(
        ["git", "-C", str(source), "status", "--porcelain", "--untracked-files=normal"],
        check=True,
        capture_output=True,
    ).stdout
    if head != args.commit or status:
        raise ValueError("package source does not match the clean requested commit")
    configured_linker = os.environ.get("LDCXXSHARED") or sysconfig.get_config_var(
        "LDCXXSHARED"
    )
    if not isinstance(configured_linker, str):
        raise ValueError("missing configured C++ linker")
    linker_words = shlex.split(configured_linker)
    if not linker_words:
        raise ValueError("empty C++ linker command")
    linker_executable = shutil.which(linker_words[0])
    if linker_executable is None or Path(linker_executable).resolve() != compiler:
        raise ValueError("configured C++ linker differs from captured compiler")
    nonce = secrets.token_hex(32)
    with tempfile.TemporaryDirectory(
        prefix="clang-carry-job-", dir=output.parent
    ) as scratch:
        capture_dir = Path(scratch) / "capture"
        capture_dir.mkdir(mode=0o700)
        package_output = Path(scratch) / "package"
        environment = {
            **os.environ,
            "CXX": str(wrapper),
            "LDCXXSHARED": shlex.join([str(wrapper), *linker_words[1:]]),
            "NC_CAPTURE_CXX": str(compiler),
            "NC_CAPTURE_DIR": str(capture_dir),
            "NC_CAPTURE_NONCE": nonce,
            "NC_CAPTURE_SOURCE_ROOT": str(source),
            "PYTHONDONTWRITEBYTECODE": "1",
            "NC_CAPTURE_XOR": "1" if args.include_xor else "0",
        }
        subprocess.run(
            [
                sys.executable,
                "-B",
                "-m",
                "devtools.checks.package_release",
                "--all-native-extensions",
                "--output-dir",
                str(package_output),
            ],
            cwd=source,
            env=environment,
            check=True,
        )
        captures = list(capture_dir.glob("clang-carry-compile-*.json"))
        if len(captures) != 1:
            raise ValueError("expected exactly one fresh carry capture")
        raw = captures[0].read_bytes()
        record = json.loads(raw)
        link_captures = list(capture_dir.glob("clang-carry-link-*.json"))
        if len(link_captures) != 2:
            raise ValueError("expected exactly two fresh native link captures")
        link_bytes = [path.read_bytes() for path in link_captures]
        links = [json.loads(data) for data in link_bytes]
        if hashlib.sha256(wrapper.read_bytes()).hexdigest() != wrapper_sha256:
            raise ValueError("capture wrapper changed during the package build")
        package = package_output / "checks/package_release"
        verification = json.loads((package / "verification.json").read_text())
        wheels = list(package.glob("*.whl"))
        if len(wheels) != 1:
            raise ValueError("expected exactly one verified wheel")
        portable = portable_capture(
            record,
            source,
            args.commit,
            nonce,
            wheels[0],
            args.compiler_sha256,
            args.target,
        )
        link_projection = verify_engine_links(record, links, wheels[0], nonce)
        if args.include_xor:
            xor_captures = list(capture_dir.glob("clang-carry-xor-compile-*.json"))
            if len(xor_captures) != 1:
                raise ValueError("expected exactly one XOR binding capture")
            xor_record = json.loads(xor_captures[0].read_bytes())
            xor_projection = verify_xor_binding_capture(
                xor_record,
                links,
                source,
                args.commit,
                nonce,
                wheels[0],
                args.compiler_sha256,
                args.target,
                expected_wheel_sha256=portable["wheel_sha256"],
                engine_capture=record,
            )
            template = (
                source
                / "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Word_Row.thy.in"
            ).read_text()
            theory = render_octal_word_theory(template, xor_projection["ast"])
            xor_projection["theory_sha256"] = hashlib.sha256(
                theory.encode()
            ).hexdigest()
            caller_theory = render_xor_caller_theory(
                (source / XOR_CALLER_TEMPLATE).read_text(),
                xor_projection["caller_ast"],
                xor_projection["ast"],
            )
            xor_projection["caller_theory_sha256"] = hashlib.sha256(
                caller_theory.encode()
            ).hexdigest()
            whole_theory = render_xor_whole_theory(
                (source / XOR_WHOLE_TEMPLATE).read_text(), xor_projection["entry_ast"]
            )
            xor_projection["whole_theory_sha256"] = hashlib.sha256(
                whole_theory.encode()
            ).hexdigest()
            if contains_volatile_reference(json.dumps(xor_projection)):
                raise ValueError("XOR evidence contains a volatile path")
            (output / "XOR_Imported_Word_Row.thy").write_text(theory)
            (output / "XOR_Imported_Caller.thy").write_text(caller_theory)
            (output / "XOR_Imported_Whole_Loop.thy").write_text(whole_theory)
            portable["xor_binding"] = xor_projection
        if (
            verification.get("wheel_sha256") != portable["wheel_sha256"]
            or verification.get("wheel") != wheels[0].name
        ):
            raise ValueError("wheel verification digest mismatch")
        semantic_verification = dict(verification)
        semantic_verification.pop("installed_python", None)
        semantic_verification.pop("wheel_file_identity", None)
        smoke = dict(semantic_verification["smoke"])
        smoke.pop("installed_path", None)
        semantic_verification["smoke"] = smoke
        serialized_verification = json.dumps(semantic_verification)
        if (
            contains_volatile_reference(serialized_verification)
            or scratch in serialized_verification
        ):
            raise ValueError("wheel verification contains an unresolved scratch path")
        retained_wheel = output / wheels[0].name
        shutil.copyfile(wheels[0], retained_wheel)
        if (
            hashlib.sha256(retained_wheel.read_bytes()).hexdigest()
            != portable["wheel_sha256"]
        ):
            raise ValueError("retained wheel digest mismatch")
        portable.update(
            {
                "scope": "scoped-native-package-diagnostic",
                "wheel": retained_wheel.name,
                "capture_sha256": hashlib.sha256(raw).hexdigest(),
                "link_capture_sha256": sorted(
                    hashlib.sha256(data).hexdigest() for data in link_bytes
                ),
                "engine_links": link_projection,
                "capture_wrapper_sha256": wrapper_sha256,
                "wheel_verification": semantic_verification,
                "wheel_verification_sha256": hashlib.sha256(
                    (package / "verification.json").read_bytes()
                ).hexdigest(),
            }
        )
        canonical = json.dumps(portable, sort_keys=True, separators=(",", ":")).encode()
        (output / "clang-carry-join.json").write_text(
            json.dumps(portable, sort_keys=True, indent=2) + "\n"
        )
        print(f"clang-carry-join-sha256: {hashlib.sha256(canonical).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

"""Render a narrow selected-row theory from an already verified typed AST.

This renderer does not authenticate a compiler capture, build, object, wheel,
caller or Python source. A separate source-linked join must provide that gate.
"""

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any, cast

from devtools.checks.installed_distribution import wheel_package_bytes
from devtools.runs import run_reported
from devtools.verification.clang_carry_join import git_source_bytes, verify_portable
from devtools.verification.clang_xor_caller_ast import verify_xor_caller_ast
from devtools.verification.clang_xor_word_ast import (
    elaborate_octal_one_row,
    verify_octal_bit_width_qualification,
)
from devtools.verification.clang_xor_word_join import XOR_HEADER, XOR_SOURCE

_DIGITS = "@XOR_WORD_DIGITS@"
_OUTLET = "@XOR_WORD_OUTLET@"
XOR_TEMPLATE = Path(
    "proofs/isabelle/families/xor_rev8/clang_word/XOR_Imported_Word_Row.thy.in"
)


def render_octal_word_theory(template: str, tree: dict[str, Any]) -> str:
    """Fill each template marker from the actual typed one-row expression."""
    if template.count(_DIGITS) != 1 or template.count(_OUTLET) != 1:
        raise ValueError("XOR template requires exactly one marker per expression")
    digits, outlet = elaborate_octal_one_row(tree)
    return template.replace(_DIGITS, digits).replace(_OUTLET, outlet)


def authenticated_octal_word_theory(
    proposal: dict[str, Any], repo: Path, wheel: Path, *, expected_sha256: str
) -> str:
    """Reconstruct theory only from an independently authenticated wheel join."""
    verify_portable(proposal, repo, wheel, expected_sha256=expected_sha256)
    raw_xor: object = proposal.get("xor_binding")
    if not isinstance(raw_xor, dict):
        raise ValueError("missing authenticated XOR binding")
    xor = cast(dict[str, Any], raw_xor)
    if xor.get("schema") != 1:
        raise ValueError("missing authenticated XOR binding")
    commit = proposal["source_commit"]
    if any(
        xor.get(name) != proposal.get(name)
        for name in ("source_commit", "source_tree", "wheel_sha256")
    ):
        raise ValueError("XOR binding source or wheel differs from join")
    if git_source_bytes(
        repo, "rev-parse", "HEAD"
    ).decode().strip() != commit or git_source_bytes(
        repo, "status", "--porcelain", "--untracked-files=normal"
    ):
        raise ValueError("XOR theory requires the clean captured source revision")
    for path in (XOR_SOURCE, XOR_HEADER, XOR_TEMPLATE):
        live = (repo / path).read_bytes()
        if live != git_source_bytes(
            repo,
            "show",
            f"{commit}:{path.as_posix() if isinstance(path, Path) else path}",
        ):
            raise ValueError("live XOR input differs from captured source")
    member: object = xor.get("wheel_member")
    digest: object = xor.get("wheel_member_sha256")
    if (
        not isinstance(member, str)
        or not member.startswith("number_compiler/kernels/_reverse_quotients.")
        or not member.endswith(".so")
        or not isinstance(digest, str)
    ):
        raise ValueError("invalid XOR wheel member identity")
    members = wheel_package_bytes(wheel)
    if member not in members or hashlib.sha256(members[member]).hexdigest() != digest:
        raise ValueError("XOR wheel member changed")
    raw_tree: object = xor.get("ast")
    if not isinstance(raw_tree, dict):
        raise ValueError("invalid XOR source AST")
    tree = cast(dict[str, Any], raw_tree)
    location: object = tree.get("loc")
    if (
        not isinstance(location, dict)
        or cast(dict[str, object], location).get("file") != XOR_HEADER
    ):
        raise ValueError("invalid XOR source AST")
    digits, outlet = elaborate_octal_one_row(tree)
    # Historical row-only receipts retain their original scope. A caller
    # claim is checked only when its same-build typed capture is present.
    caller = xor.get("caller_ast")
    if caller is not None:
        if not isinstance(caller, dict):
            raise ValueError("invalid XOR caller typed AST")
        caller_fields = cast(dict[str, Any], caller)
        caller_location: object = caller_fields.get("loc")
        if (
            not isinstance(caller_location, dict)
            or cast(dict[str, object], caller_location).get("file") != XOR_HEADER
        ):
            raise ValueError("invalid XOR caller declaration header")
        verify_xor_caller_ast(caller_fields, tree)
        verify_octal_bit_width_qualification(tree, (repo / XOR_HEADER).read_bytes())
    if xor.get("hol_digits") != digits or xor.get("hol_outlet") != outlet:
        raise ValueError("XOR AST elaboration changed")
    theory = render_octal_word_theory((repo / XOR_TEMPLATE).read_text(), tree)
    if hashlib.sha256(theory.encode()).hexdigest() != xor.get("theory_sha256"):
        raise ValueError("XOR theory digest differs from authenticated join")
    return theory


def verify_emitted_octal_word_theory(
    proposal: dict[str, Any],
    repo: Path,
    wheel: Path,
    emitted: Path,
    *,
    expected_sha256: str,
) -> str:
    """Reject stale or changed emitted bytes before and after a proof build."""
    theory = authenticated_octal_word_theory(
        proposal, repo, wheel, expected_sha256=expected_sha256
    )
    data = theory.encode()
    if emitted.read_bytes() != data:
        raise ValueError("emitted XOR theory differs from authenticated capture")
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--join", type=Path, required=True)
    parser.add_argument("--join-sha256", required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--wheel", type=Path, required=True)
    parser.add_argument("--theory", type=Path, required=True)
    args = parser.parse_args()
    proposal = json.loads(args.join.read_text())
    digest = verify_emitted_octal_word_theory(
        proposal, args.repo, args.wheel, args.theory, expected_sha256=args.join_sha256
    )
    print(json.dumps({"xor_theory_sha256": digest, "join_sha256": args.join_sha256}))
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))

"""Exercise protected text through Isabelle's installed outer and ML lexers."""

import pytest

from devtools.checks.isabelle_format_ratchet import (
    DEFAULT_ISABELLE,
    introduced_debt,
    lex_batch,
    whitespace_debt,
)
from devtools.paths import repository_root

pytestmark = pytest.mark.validation


def test_native_token_and_space_boundaries() -> None:
    protected = (
        b"(* inner (* nested *)  \n\n\n*)\n"
        b"text \\<open>quoted  \n\n\n\\<close>\n"
        b'ML \\<open>val x = "abc"  \n\n\n\\<close>\n'
        b'lemma sample: "x \\<le> x" by simp\n'
    )
    ml = b'val a = "x\\\n  \\y" (* (* nested *) *)\n'
    changes = (
        (protected, "outer"),
        (protected.replace(b"sample:", b"sample :"), "outer"),
        (protected.replace(b"nested", b"changed"), "outer"),
        (protected.replace(b"quoted", b"changed"), "outer"),
        (protected.replace(b"abc", b"xyz"), "outer"),
        (protected.replace(b"le>", b"ge>"), "outer"),
        (ml, "ml"),
        (ml.replace(b"  ", b"   "), "ml"),
        (ml.replace(b"nested", b"changed"), "ml"),
        (ml.replace(b"val a", b"vala"), "ml"),
        (ml.replace(b"val a", b"val  a"), "ml"),
    )
    rows = lex_batch(repository_root(), DEFAULT_ISABELLE, changes)
    assert rows == lex_batch(repository_root(), DEFAULT_ISABELLE, changes)
    assert not whitespace_debt(protected, rows[0][0])
    assert not whitespace_debt(ml, rows[6][0])
    keys = [key for _, key in rows]
    assert keys[0] == keys[1] and keys[0] not in keys[2:6]
    assert keys[6] == keys[10] and keys[6] not in keys[7:10]


def test_only_new_whitespace_is_refused() -> None:
    before = b"lemma a  \n\n\nend\n"
    after = b"begin\n" + before + b"new  \n\n\n"
    assert introduced_debt(before, after, b"S" * len(before), b"S" * len(after)) == (
        (6, "trailing whitespace"),
        (8, "extra blank line"),
    )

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


def test_ml_antiquotation_protects_nested_content_and_checks_exterior() -> None:
    source = b"val t = @{term \\<open>True  \n\n\n\\<close>};  \n\n\nval x = 1\n"
    cleaned = source.replace(b"};  \n\n\n", b"};\n\n")
    changed_antiquote = cleaned.replace(b"True", b"False")
    changed_comment = b"val x = @{term \\<open>True (* changed *)\\<close>}\n"
    original_comment = changed_comment.replace(b"changed", b"original")
    cases = tuple(
        (value, "ml")
        for value in (
            source,
            cleaned,
            changed_antiquote,
            changed_comment,
            original_comment,
        )
    )
    rows = lex_batch(repository_root(), DEFAULT_ISABELLE, cases)
    assert whitespace_debt(source, rows[0][0]) == {
        (3, "trailing whitespace"),
        (5, "extra blank line"),
    }
    assert not whitespace_debt(cleaned, rows[1][0])
    assert rows[0][1] == rows[1][1]
    assert rows[1][1] != rows[2][1]
    assert rows[3][1] != rows[4][1]

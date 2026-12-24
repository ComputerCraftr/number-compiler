"""Ordinary integration refuses mixed domains and changed proof commands."""

import pytest

from devtools.checks.integration_scope import proof_paths, rename_map


def _row(path: str) -> str:
    return f":100644 100644 abcd abef M\0{path}\0"


def test_registered_proof_paths_and_stable_names() -> None:
    root = "proofs/isabelle/families/example/"
    old = root + "session/Old_Name.thy"
    new = root + "session/New_Name.thy"
    change = f":100644 100644 abcd abef R080\0{old}\0{new}\0"
    assert proof_paths(_row(root + "ROOT") + change) == [
        (root + "ROOT", root + "ROOT"),
        (old, new),
    ]
    names: dict[str, str] = {}
    rename_map("lemma family_old: True", "lemma family_new: True", names)
    with pytest.raises(ValueError, match="inconsistent"):
        rename_map("lemma family_old: True", "lemma family_next: True", names)


@pytest.mark.parametrize(
    "path",
    [
        "src/number_compiler/kernels.py",
        "tests/conftest.py",
        "devtools/checks/release.py",
        "pyproject.toml",
        "docs/index.md",
        "proofs/isabelle/ROOTS",
        "proofs/isabelle/families/example/Native.ML",
    ],
)
def test_proof_scope_rejects_mixed_paths(path: str) -> None:
    with pytest.raises(ValueError):
        proof_paths(_row("proofs/isabelle/families/example/A.thy") + _row(path))


@pytest.mark.parametrize("edit", ["", "A", "T", "D"])
def test_unknown_or_nonregular_change_refused(edit: str) -> None:
    with pytest.raises(ValueError):
        proof_paths(
            f":100644 120000 abcd abef {edit}\0proofs/isabelle/families/x/A.thy\0"
        )


@pytest.mark.parametrize(
    "after",
    [
        "lemma family_b: False",
        "export_code family_b",
        "lemma family_b: 1=1",
        "ML_file family_b",
        "lemma external_case: True",
    ],
)
def test_executable_or_unmapped_rename_refused(after: str) -> None:
    with pytest.raises(ValueError):
        rename_map("lemma family_a: True", after, {})

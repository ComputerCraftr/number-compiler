"""Keep proof inputs clone-local, including helpers outside the proof tree."""

from __future__ import annotations

import re
from pathlib import Path

from devtools.checks.source_discovery import authored_files

_WHEEL_READERS = {
    "devtools/checks/acceptance_native.py",
    "devtools/checks/installed_distribution.py",
    "tests/repository/test_acceptance_native_stage.py",
    "tests/repository/test_installed_contents.py",
    "tests/repository/test_release_lanes.py",
}
_ARCHIVE = re.compile(
    r"\b(?:zipimport|unpack_archive|unzip|gunzip|extractall|bsdtar|7z)\b"
    r"|\.zip\b(?!\s*\()|\b(?:curl|wget)\b|\b(?:urllib\.request|urlretrieve|urlopen)\b",
    re.I,
)
_EXTERNAL = re.compile(
    r"https?://|/(?:tmp|Users|home|private/tmp|var/tmp|Volumes)/|~/|\bDownloads\b"
    r"|\b(?:runpy|importlib|httpx|urlopen)\b"
    r"|\b(?:exec|__import__|system|home)\s*\(",
    re.I,
)
_ARCHIVE_SUFFIXES = {".zip", ".pyz", ".tar", ".tgz", ".gz", ".xz", ".7z"}


def _proof_owned(name: str) -> bool:
    return name.startswith(("proofs/", "devtools/verification/")) or (
        name.startswith("devtools/checks/")
        and any(part in name for part in ("isabelle", "proof", "certificate"))
    )


def proof_source_violations(
    root: Path, *, sources: tuple[Path, ...] | None = None
) -> tuple[str, ...]:
    """Reject archive readers even when moved to an unrelated helper module."""
    root = root.resolve()
    problems: list[str] = []
    retired = root / "proofs/certificates"
    if retired.exists() or retired.is_symlink():
        problems.append("proofs/certificates is retired")
    paths = sources if sources is not None else authored_files(root)
    # Git discovery omits broken symlinks and links to directories.
    for directory in (root / "proofs", root / "devtools/verification"):
        if directory.is_symlink():
            problems.append(f"{directory.relative_to(root)}: linked proof tree")
        elif directory.is_dir():
            problems.extend(
                f"{p.relative_to(root)}: linked proof input"
                for p in sorted(directory.rglob("*"))
                if p.is_symlink()
            )
    for path in paths:
        name = path.relative_to(root).as_posix()
        if name.startswith("proofs/certificates/") or name in {
            "devtools/checks/proof_source_policy.py",
            "tests/repository/test_proof_source_policy.py",
        }:
            continue
        owned = _proof_owned(name)
        suffix = path.suffix.lower()
        if suffix in _ARCHIVE_SUFFIXES:
            problems.append(f"{name}: archived input")
            continue
        if not owned and suffix not in {
            ".py",
            ".sh",
            ".bash",
            ".ml",
            ".thy",
            ".sml",
            ".c",
            ".cpp",
            ".yml",
            ".yaml",
            "",
        }:
            continue
        if path.is_symlink():
            if not name.startswith(("proofs/", "devtools/verification/")):
                problems.append(f"{name}: linked helper")
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            if owned:
                problems.append(f"{name}: binary proof input")
            continue
        if (
            _ARCHIVE.search(text)
            or (re.search(r"\bzipfile\b", text, re.I) and name not in _WHEEL_READERS)
            or (
                re.search(r"\btarfile\b", text)
                and name
                not in {
                    "devtools/maintenance/artifact_retention.py",
                    "tests/repository/test_artifact_retention.py",
                }
            )
            or (owned and re.search(r"\b(?:import|from)\s+requests\b", text))
            or (owned and _EXTERNAL.search(text))
        ):
            problems.append(f"{name}: external proof input mechanism")
    return tuple(problems)


def main() -> int:
    """Check proof sources independently from a clean checkout."""
    from devtools.paths import repository_root

    violations = proof_source_violations(repository_root())
    for problem in violations:
        print(problem)
    return int(bool(violations))


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

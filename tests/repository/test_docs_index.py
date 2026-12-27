"""Documentation navigation and evidence cannot conceal missing or stale claims."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks.docs_index import check_docs
from devtools.checks.sprint_scaffold import refresh_index, scaffold, sunday


def _fixture(root: Path) -> None:
    docs = root / "docs"
    docs.mkdir()
    (docs / "index.md").write_text("# Index\n\n[Paper](paper.md#proof)\n")
    (docs / "paper.md").write_text("# Paper\n\n## Proof\n\nConditional result.\n")
    (docs / "catalog.toml").write_text(
        "[size_policy]\nversion=1\nreadme=120\nindex=150\narchitecture=250\ndevelopment_index=250\nledger=250\nrelease_status=150\nguide=1000\n"
        '[[document]]\nid="index"\npath="docs/index.md"\n'
        'kind="index"\ntopic="navigation"\nstatus="current"\n'
        '[[document]]\nid="paper"\npath="docs/paper.md"\n'
        'kind="research"\ntopic="arithmetic"\nstatus="current"\n'
    )


def test_complete_index_and_proof_link_pass(tmp_path: Path) -> None:
    _fixture(tmp_path)
    assert check_docs(tmp_path) == ()


def test_missing_heading_and_unindexed_note_are_reported(tmp_path: Path) -> None:
    _fixture(tmp_path)
    (tmp_path / "docs/paper.md").write_text("# A different result\n")
    (tmp_path / "docs/unreviewed.md").write_text("# Unreviewed\n")
    errors = check_docs(tmp_path)
    assert any("missing local heading" in error for error in errors)
    assert any("not catalogued" in error for error in errors)


def test_duplicate_research_and_supersession_cycle_fail(tmp_path: Path) -> None:
    _fixture(tmp_path)
    with (tmp_path / "docs/catalog.toml").open("a") as stream:
        stream.write(
            'supersedes=["second"]\n[[document]]\nid="second"\n'
            'path="docs/second.md"\nkind="research"\ntopic="arithmetic"\n'
            'status="current"\nsupersedes=["paper"]\n'
        )
    (tmp_path / "docs/second.md").write_text("# Second\n")
    errors = check_docs(tmp_path)
    assert any("multiple current" in error for error in errors)
    assert any("supersession cycle" in error for error in errors)


def test_artifact_and_path_escape_rejected_but_code_examples_ignored(
    tmp_path: Path,
) -> None:
    _fixture(tmp_path)
    (tmp_path / "run.log").write_text("local evidence\n")
    (tmp_path / "docs/paper.md").write_text(
        "# Paper\n\n## Proof\n\n[Raw](../run.log)\n"
        "[Outside](../../outside.md)\n```md\n[Example](absent.md)\n```\n"
    )
    errors = check_docs(tmp_path)
    assert any("raw run artifact" in error for error in errors)
    assert any("escapes repository" in error for error in errors)
    assert not any("absent.md" in error for error in errors)


def test_checkpoint_requires_provenance(tmp_path: Path) -> None:
    _fixture(tmp_path)
    catalog = tmp_path / "docs/catalog.toml"
    catalog.write_text(catalog.read_text().replace('kind="research"', 'kind="sprint"'))
    assert any("missing provenance" in error for error in check_docs(tmp_path))


@pytest.mark.parametrize(
    ("start", "folder", "end", "error"),
    [
        ("2026-09-27", "2026-09-27", "2026-10-03", None),
        ("2026-09-21", "2026-09-21", "2026-09-27", "must be a Sunday"),
        ("2026-09-27", "2026-09-20", "2026-10-03", "folder must match"),
        ("2026-09-27", "2026-09-27", "2026-10-04", "must declare"),
        ("not-a-date", "2026-09-27", "2026-10-03", "invalid sprint"),
    ],
)
def test_sprint_calendar_boundaries(
    tmp_path: Path, start: str, folder: str, end: str, error: str | None
) -> None:
    _fixture(tmp_path)
    relative = f"docs/sprints/week-of-{folder}/README.md"
    sprint = tmp_path / relative
    sprint.parent.mkdir(parents=True)
    sprint.write_text(
        f"# Sprint\n\nPeriod: {start} through {end} (Sunday–Saturday).\n"
        "\n## Provenance\n\nHistorical evidence.\n"
    )
    with (tmp_path / "docs/catalog.toml").open("a") as stream:
        stream.write(
            f'[[document]]\nid="sprint"\npath="{relative}"\n'
            'kind="sprint"\ntopic="repository"\nstatus="current"\n'
            f'week_start="{start}"\n'
        )
    if error is None:
        refresh_index(sprint.parent, sunday(start))
        index = tmp_path / "docs/index.md"
        index.write_text(
            index.read_text()
            + f"\n## Sprint history and provenance\n\n[Week]({relative.removeprefix('docs/')})\n"
        )
    errors = check_docs(tmp_path)
    if error is None:
        assert errors == ()
    else:
        assert any(error in message for message in errors)


def test_latest_registered_sunday_must_appear_in_sprint_history(tmp_path: Path) -> None:
    _fixture(tmp_path)
    index = tmp_path / "docs/index.md"
    index.write_text(index.read_text() + "\n## Sprint history and provenance\n")
    scaffold(tmp_path, "2026-09-27", "first", "First")
    scaffold(tmp_path, "2026-10-04", "second", "Second")
    newest = "sprints/week-of-2026-10-04/README.md"
    index.write_text(
        index.read_text()
        + f"\n[New]({newest})\n[Old](sprints/week-of-2026-09-27/README.md)\n"
    )
    text = index.read_text()
    # A stale index and a link outside the history section both fail.
    index.write_text(
        text.replace(f"]({newest})", "](sprints/week-of-2026-09-27/README.md)")
    )
    assert any(
        "latest registered sprint is not linked" in error
        for error in check_docs(tmp_path)
    )
    index.write_text(index.read_text() + f"\n## Other\n\n[New]({newest})\n")
    assert any(
        "latest registered sprint is not linked" in error
        for error in check_docs(tmp_path)
    )
    index.write_text(
        index.read_text().split("\n## Other")[0] + f"\n[unused]: {newest}\n"
    )
    assert any(
        "latest registered sprint is not linked" in error
        for error in check_docs(tmp_path)
    )
    index.write_text(index.read_text() + "\n[Newest week][unused]\n")
    assert check_docs(tmp_path) == ()
    index.write_text(text)
    assert check_docs(tmp_path) == ()


def test_repository_documentation_is_indexed_and_links_resolve() -> None:
    from devtools.paths import repository_root

    assert check_docs(repository_root()) == ()


@pytest.fixture
def tracked_docs(tmp_path: Path) -> Path:
    _fixture(tmp_path)
    subprocess.run(["git", "init", "--quiet", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "docs"], check=True)
    return tmp_path


@pytest.mark.parametrize(
    "name",
    [
        "README.md",
        "docs/archive/supplied.md",
        "devtools/cutovers/README.md",
        "tests/support/oeis/README.md",
    ],
)
def test_link_policy_checks_all_tracked_markdown(tracked_docs: Path, name: str) -> None:
    page = tracked_docs / name
    page.parent.mkdir(parents=True, exist_ok=True)
    guide = "../" * len(Path(name).parent.parts) + "docs/paper.md"
    page.write_text(f"[Guide][guide]\n\n[guide]: {guide}#proof\n")
    subprocess.run(["git", "-C", str(tracked_docs), "add", name], check=True)
    assert check_docs(tracked_docs) == ()

    page.write_text(f"[Guide][guide]\n\n[guide]: {guide}#renamed\n")
    assert check_docs(tracked_docs) == (
        f"{name}:3: missing local heading: {guide}#renamed",
    )

    page.write_text(f"[Guide]({guide.replace('paper.md', 'old.md')})\n")
    assert check_docs(tracked_docs) == (
        f"{name}:1: missing local link: {guide.replace('paper.md', 'old.md')}",
    )


def test_local_links_cannot_depend_on_untracked_files_or_directories(
    tracked_docs: Path,
) -> None:
    local = tracked_docs / "local"
    local.mkdir()
    (local / "notes.md").write_text("# Notes\n")
    (tracked_docs / "docs/index.md").write_text(
        "[Notes](../local/notes.md#notes)\n[Folder](../local/)\n"
        "[External](https://example.org/unchecked.md)\n"
    )
    assert check_docs(tracked_docs) == (
        "docs/index.md:1: untracked local link target: ../local/notes.md#notes",
        "docs/index.md:2: untracked local link target: ../local/",
    )

    subprocess.run(["git", "-C", str(tracked_docs), "add", "local"], check=True)
    assert check_docs(tracked_docs) == ()


@pytest.mark.parametrize(
    "markdown",
    [
        "[A link with\na wrapped label](\n  paper.md#proof)\n",
        "[A reference link][paper]\n\n[paper]:\n  paper.md#proof\n",
    ],
)
def test_wrapped_markdown_links_are_checked(tracked_docs: Path, markdown: str) -> None:
    index = tracked_docs / "docs/index.md"
    index.write_text(markdown)
    assert check_docs(tracked_docs) == ()

    (tracked_docs / "docs/paper.md").write_text("# Paper\n\n## Renamed\n")
    assert check_docs(tracked_docs) == (
        f"docs/index.md:{len(markdown.splitlines())}: missing local heading: paper.md#proof",
    )


def test_scaffold_preserves_authored_topic_and_registers_new_category(
    tmp_path: Path,
) -> None:
    _fixture(tmp_path)
    index = tmp_path / "docs/index.md"
    index.write_text(index.read_text() + "\n## Sprint history and provenance\n")
    path = scaffold(tmp_path, "2026-09-27", "new-category", "A new category")
    original = (
        path.read_text() + "\n## Actual experiment\n\nSource abc; two failures.\n"
    )
    path.write_text(original)
    scaffold(tmp_path, "2026-09-27", "new-category", "A changed title")
    assert path.read_text() == original
    assert (
        "[A new category](new-category.md) | 1"
        in (path.parent / "README.md").read_text()
    )
    assert not refresh_index(path.parent, sunday("2026-09-27"), check=True)
    index.write_text(
        index.read_text() + "\n[Week](sprints/week-of-2026-09-27/README.md)\n"
    )
    assert check_docs(tmp_path) == ()


def test_stale_topic_count_and_missing_template_section_fail(tmp_path: Path) -> None:
    _fixture(tmp_path)
    path = scaffold(tmp_path, "2026-09-27", "accounting", "Accounting")
    path.write_text(path.read_text().replace("## Changes", "## Extra record"))
    errors = check_docs(tmp_path)
    assert any("missing sprint topic section: Changes" in error for error in errors)
    assert any("topic links/counts are stale" in error for error in errors)


def test_cli_capability_table_and_parser_examples_are_current() -> None:
    from devtools.checks.cli_docs import check_cli_docs
    from devtools.paths import repository_root

    assert check_cli_docs(repository_root()) == []


def test_cli_example_validation_never_executes_arithmetic(tmp_path: Path) -> None:
    from devtools.checks.cli_docs import check_cli_docs

    (tmp_path / "README.md").write_text(
        "```sh\nnumber-compiler collatz --nth 8 --seed 27\n"
        "number-compiler collatz --nth 8 --seed 27 --info mirror\n```\n"
    )
    errors = check_cli_docs(tmp_path)
    assert len(errors) == 1
    assert "invalid CLI example" in errors[0]


def test_development_native_cli_examples_are_validated(tmp_path: Path) -> None:
    from devtools.checks.cli_docs import check_cli_docs

    (tmp_path / "docs").mkdir()
    (tmp_path / "docs/development.md").write_text(
        "```bash\nNUMBER_COMPILER_ENABLE_NATIVE_REVERSE=1 "
        "number-compiler 5rev10 --seed 73 --unsupported-selector\n```\n"
    )
    errors = check_cli_docs(tmp_path)
    assert len(errors) == 1
    assert "docs/development.md:2: invalid CLI example" in errors[0]


def test_long_fences_keep_short_fence_examples_literal(tmp_path: Path) -> None:
    _fixture(tmp_path)
    (tmp_path / "docs/paper.md").write_text(
        "# Paper\n\n## Proof\n\n````md\n```md\n[Literal](absent.md)\n"
        "```\n````\n[Broken](missing.md)\n"
    )
    errors = check_docs(tmp_path)
    assert any("missing.md" in error for error in errors)
    assert not any("absent.md" in error for error in errors)


@pytest.mark.parametrize("false_closer", ["```python", "~~~", "``"])
def test_unclosed_fence_cannot_hide_document_links(
    tmp_path: Path, false_closer: str
) -> None:
    _fixture(tmp_path)
    (tmp_path / "docs/paper.md").write_text(
        f"# Paper\n\n## Proof\n\n```md\nliteral\n{false_closer}\n"
    )
    assert any("unclosed Markdown code fence" in e for e in check_docs(tmp_path))


def test_landing_size_guard_thresholds() -> None:
    from devtools.checks.docs_index import size_changes

    def lines(n: int) -> str:
        return "line\n" * n

    policy = {
        "version": 1,
        "readme": 120,
        "index": 150,
        "architecture": 250,
        "development_index": 250,
        "ledger": 250,
        "release_status": 150,
        "guide": 1000,
    }
    old = {"README.md": ("index", lines(120)), "docs/cli.md": ("guide", lines(1100))}
    assert size_changes(old, {"README.md": ("index", lines(121))}, policy=policy)
    assert size_changes(
        {"docs/development.md": ("guide", lines(250))},
        {"docs/development.md": ("guide", lines(251))},
        policy=policy,
    )
    assert size_changes(
        {"docs/architecture/part.md": ("architecture", lines(250))},
        {"docs/architecture/part.md": ("architecture", lines(251))},
        policy=policy,
    )
    assert size_changes(old, {"docs/cli.md": ("guide", lines(1101))}, policy=policy)
    assert not size_changes(old, {"docs/cli.md": ("guide", lines(1099))}, policy=policy)
    assert not size_changes(
        old, {"README.md": ("index", lines(121))}, policy=policy, reviewed=True
    )
    assert size_changes(
        {"docs/cli.md": ("guide", lines(100))},
        {"docs/cli.md": ("guide", lines(111))},
        policy=policy,
    )
    assert not size_changes(
        {"docs/cli.md": ("guide", lines(100))},
        {"docs/cli.md": ("guide", lines(110))},
        policy=policy,
    )


def test_unverified_generated_content_counts_toward_size() -> None:
    from devtools.checks.docs_index import size_changes

    old = {"README.md": ("index", "line\n" * 120)}
    generated = "<!-- sprint-topics:start -->\ngenerated\n<!-- sprint-topics:end -->\n"
    policy = {
        "version": 1,
        "readme": 120,
        "index": 150,
        "architecture": 250,
        "development_index": 250,
        "ledger": 250,
        "release_status": 150,
        "guide": 1000,
    }
    assert size_changes(
        old, {"README.md": ("index", "line\n" * 120 + generated)}, policy=policy
    )


def test_landing_range_uses_commit_scope_and_verified_changed_tables(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import docs_index

    def git(*args: str) -> str:
        return subprocess.check_output(("git", *args), cwd=tmp_path, text=True).strip()

    def commit(subject: str) -> str:
        git("add", "--all")
        git("commit", "-m", subject)
        return git("rev-parse", "HEAD")

    git("init", "-q")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    (tmp_path / "README.md").write_text("readme\n")
    docs = tmp_path / "docs"
    docs.mkdir()
    (docs / "catalog.toml").write_text(
        "[size_policy]\nversion=1\nreadme=120\nindex=150\narchitecture=250\ndevelopment_index=250\nledger=250\nrelease_status=150\nguide=1000\n"
        '[[document]]\npath="docs/cli.md"\nkind="guide"\n'
    )
    old_block = "<!-- cli-test:start -->\nold\n<!-- cli-test:end -->"
    new_block = "<!-- cli-test:start -->\nnew\nextra\n<!-- cli-test:end -->"
    cli = docs / "cli.md"
    cli.write_text("prose\n" * 1000 + old_block + "\n")
    base = commit("docs: initial")
    cli.write_text("prose\n" * 1000 + new_block + "\n")
    candidate = commit("docs: ordinary change")

    def absent(_root: Path, _rev: str) -> None:
        return None

    def generated(_root: Path, rev: str) -> tuple[str, ...]:
        return (old_block,) if rev == base else (new_block,)

    monkeypatch.setattr(docs_index, "_verified_cli_blocks", absent)
    assert docs_index.check_landing_sizes(tmp_path, base, candidate)
    monkeypatch.setattr(
        docs_index,
        "_verified_cli_blocks",
        generated,
    )
    assert not docs_index.check_landing_sizes(tmp_path, base, candidate)
    cli.write_text("prose\n" * 1001 + new_block + "\n")
    unreviewed = commit("docs: add prose")
    assert docs_index.check_landing_sizes(tmp_path, base, unreviewed)
    assert not docs_index.check_landing_sizes(
        tmp_path, base, unreviewed, "Reviewed structure and split plan"
    )
    git("commit", "--allow-empty", "-m", "docs(docs-refactor): restructure guide")
    approved = git("rev-parse", "HEAD")
    assert docs_index.check_landing_sizes(tmp_path, base, approved)
    assert not docs_index.check_landing_sizes(
        tmp_path, base, approved, "Reviewed the guide structure thoroughly"
    )
    catalog = docs / "catalog.toml"
    catalog.write_text(catalog.read_text().replace("guide=1000", "guide=2000"))
    changed_policy = commit("docs: raise ceiling")
    assert docs_index.check_landing_sizes(tmp_path, approved, changed_policy)
    assert docs_index.check_landing_sizes(
        tmp_path, approved, changed_policy, "Reviewed the policy and structural impact"
    )
    git("commit", "--allow-empty", "-m", "docs(docs-refactor): revise policy")
    scoped_policy = git("rev-parse", "HEAD")
    assert docs_index.check_landing_sizes(tmp_path, approved, scoped_policy)
    assert not docs_index.check_landing_sizes(
        tmp_path, approved, scoped_policy, "Reviewed the policy and structural impact"
    )
    catalog.write_text(catalog.read_text().replace("guide=2000", "guide=-1"))
    invalid_policy = commit("docs(docs-refactor): invalid policy")
    with pytest.raises(ValueError, match="positive integer"):
        docs_index.check_landing_sizes(tmp_path, scoped_policy, invalid_policy)


def test_landing_invokes_real_docs_and_exact_range_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.checks import docs_index, main_landing

    seen: list[tuple[str, str, str]] = []

    def fake_git(*args: str, **_kwargs: object) -> bytes:
        if args == ("rev-parse", "--show-toplevel"):
            return str(Path.cwd()).encode()
        if args[:2] == ("symbolic-ref", "-q"):
            return b"refs/heads/topic"
        if args[:2] == ("diff", "--name-only") and args[-2:] == ("docs", "README.md"):
            return b"docs/cli.md\n"
        return b""

    def noop(*_args: object, **_opts: object) -> None:
        pass

    def identity(*_args: object) -> dict[str, str]:
        return {}

    def valid(_root: Path) -> tuple[str, ...]:
        return ()

    def invalid(_root: Path) -> tuple[str, ...]:
        return ("invalid docs",)

    def sizes(_root: Path, base: str, head: str, review: str) -> tuple[str, ...]:
        seen.append((base, head, review))
        return ()

    monkeypatch.setattr(main_landing, "git", fake_git)
    monkeypatch.setattr(main_landing, "require_active_handoff", noop)
    monkeypatch.setattr(main_landing, "landing_identity", identity)
    monkeypatch.setattr(docs_index, "check_docs", valid)
    monkeypatch.setattr(
        docs_index,
        "check_landing_sizes",
        sizes,
    )
    monkeypatch.delenv("DOCS_STRUCTURAL_REVIEW", raising=False)
    main_landing.preflight("docs", "old-sha", "new-sha")
    assert seen == [("old-sha", "new-sha", "")]
    monkeypatch.setattr(docs_index, "check_docs", invalid)
    with pytest.raises(ValueError, match="invalid docs"):
        main_landing.preflight("docs", "old-sha", "new-sha")

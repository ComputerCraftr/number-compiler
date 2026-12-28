"""Validate maintained documentation without executing research or using the network."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from bisect import bisect_right
from collections import Counter
from collections.abc import Iterator
from datetime import date, timedelta
from itertools import accumulate
from pathlib import Path
from typing import TypeGuard
from urllib.parse import unquote, urlsplit

from devtools.checks.sprint_scaffold import HEADINGS, refresh_index
from devtools.paths import repository_root

_LINK = re.compile(
    r"!?\[(?:[^\]\n]|\n(?![ \t]*\n))*\]"
    r"\([ \t]*(?:\n[ \t]*)?(<[^>\n]+>|[^)\s]+)(?:\s+[^)]*)?\)"
)
_REFERENCE = re.compile(
    r"^ {0,3}\[[^\]\n]+\]:[ \t]*(?:\n[ \t]*)?(<[^>\n]+>|\S+)", re.MULTILINE
)
_RAW = {".log", ".json", ".xml", ".prof", ".pstats", ".jsonl"}
_STATUSES = {"current", "superseded", "historical", "rejected"}


def _string_keyed_record(value: object) -> dict[str, object] | None:
    if not _object_dictionary(value):
        return None
    result: dict[str, object] = {}
    for key, item in value.items():
        if type(key) is not str:
            return None
        result[key] = item
    return result


def _object_dictionary(value: object) -> TypeGuard[dict[object, object]]:
    return type(value) is dict


def _object_list(value: object) -> TypeGuard[list[object]]:
    return type(value) is list


def _exact_string(value: object) -> TypeGuard[str]:
    return type(value) is str


def _string_list(value: object) -> tuple[str, ...] | None:
    if not _object_list(value):
        return None
    result: list[str] = []
    for item in value:
        if not _exact_string(item):
            return None
        result.append(item)
    return tuple(result)


def _markdown_lines(text: str) -> tuple[list[tuple[int, str]], int | None]:
    """Find prose outside code fences and report an unclosed opener."""
    result: list[tuple[int, str]] = []
    fence = ""
    opening: int | None = None
    for number, line in enumerate(text.splitlines(), 1):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line)
        if fence:
            if (
                marker
                and marker[1][0] == fence[0]
                and len(marker[1]) >= len(fence)
                and not marker[2].strip()
            ):
                fence = ""
                opening = None
            continue
        if marker and not (marker[1][0] == "`" and "`" in marker[2]):
            fence = marker[1]
            opening = number
            continue
        result.append((number, line))
    return result, opening


def _lines(text: str) -> list[tuple[int, str]]:
    return _markdown_lines(text)[0]


def _link_targets(lines: list[tuple[int, str]]) -> Iterator[tuple[int, str]]:
    if not lines:
        return
    # Blank rows preserve line numbers and prevent links spanning a fenced block.
    prose = [""] * lines[-1][0]
    for number, line in lines:
        prose[number - 1] = line
    offsets = list(accumulate((len(line) + 1 for line in prose), initial=0))
    markdown = "\n".join(prose)
    for pattern in (_LINK, _REFERENCE):
        for match in pattern.finditer(markdown):
            yield bisect_right(offsets, match.start(1)), match[1]


def _anchors(text: str) -> set[str]:
    found: set[str] = set()
    counts: Counter[str] = Counter()
    for _number, line in _lines(text):
        if re.match(r"^#{1,6}\s", line):
            title = re.sub(r"^#+\s+|\s+#+\s*$", "", line).lower()
            title = re.sub(r"[^\w\s-]", "", title).replace(" ", "-")
            count = counts[title]
            found.add(title if not count else f"{title}-{count}")
            counts[title] += 1
        found.update(re.findall(r'<a\s+(?:name|id)=["\x27]([^"\x27]+)', line))
    return found


def _tracked(root: Path) -> set[str] | None:
    if not (root / ".git").exists():
        return None
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z"],
        capture_output=True,
        check=True,
    )
    return {p.decode() for p in result.stdout.split(b"\0") if p}


def _local_path(root: Path, value: str) -> Path | None:
    path = (root / value).resolve()
    return path if path.is_relative_to(root) else None


def _sprint_errors(name: str, kind: str, week_start: object, text: str) -> list[str]:
    """Weekly indexes and topics share an explicit Sunday calendar boundary."""
    prefix = f"{name}:1:"
    if not isinstance(week_start, str):
        return [f"{prefix} sprint requires an ISO date string in week_start"]
    try:
        start = date.fromisoformat(week_start)
    except ValueError:
        return [f"{prefix} invalid sprint week_start: {week_start}"]
    if start.weekday() != 6 or start.isoformat() != week_start:
        return [f"{prefix} sprint week_start must be a Sunday (YYYY-MM-DD)"]
    expected = f"docs/sprints/week-of-{week_start}"
    errors: list[str] = []
    if Path(name).parent.as_posix() != expected:
        errors.append(f"{prefix} sprint folder must match week_start: {expected}")
    if kind == "sprint":
        period = (
            f"Period: {start} through {start + timedelta(days=6)} (Sunday–Saturday)."
        )
        if Path(name).name != "README.md" or period not in text.splitlines():
            errors.append(
                f"{prefix} sprint index must declare its Sunday–Saturday period"
            )
    elif kind == "sprint-topic":
        period = (
            f"Period: {start} through {start + timedelta(days=6)} (Sunday–Saturday)."
        )
        if period not in text.splitlines():
            errors.append(
                f"{prefix} sprint topic must declare its Sunday–Saturday period"
            )
        for heading in HEADINGS:
            if f"## {heading}" not in text.splitlines():
                errors.append(f"{prefix} missing sprint topic section: {heading}")
    return errors


def _link_errors(
    root: Path,
    path: Path,
    tracked_targets: set[str] | None,
    anchors: dict[Path, set[str]],
    *,
    durable: bool,
) -> list[str]:
    errors: list[str] = []
    relative = path.relative_to(root)
    lines, opening = _markdown_lines(path.read_text())
    if opening is not None:
        errors.append(f"{relative}:{opening}: unclosed Markdown code fence")
    for number, target in _link_targets(lines):
        parts = urlsplit(target.strip("<>"))
        if parts.scheme or parts.netloc:
            continue
        destination = (
            (path.parent / unquote(parts.path)).resolve() if parts.path else path
        )
        prefix = f"{relative}:{number}:"
        if not destination.is_relative_to(root):
            errors.append(f"{prefix} link escapes repository: {target}")
        elif not destination.exists():
            errors.append(f"{prefix} missing local link: {target}")
        elif durable and destination.suffix in _RAW:
            errors.append(f"{prefix} durable page links a raw run artifact: {target}")
        elif (
            tracked_targets is not None
            and destination.relative_to(root).as_posix() not in tracked_targets
        ):
            errors.append(f"{prefix} untracked local link target: {target}")
        elif (
            parts.fragment
            and destination.suffix.lower() == ".md"
            and destination.is_file()
        ):
            if destination not in anchors:
                anchors[destination] = _anchors(destination.read_text())
            if unquote(parts.fragment) not in anchors[destination]:
                errors.append(f"{prefix} missing local heading: {target}")
    return errors


def _repository_link_errors(
    root: Path, catalogued: set[str], tracked: set[str] | None
) -> list[str]:
    documents = catalogued | {"README.md"}
    tracked_targets: set[str] | None = None
    if tracked is not None:
        documents.update(name for name in tracked if Path(name).suffix.lower() == ".md")
        # Git records files, so a link to a directory needs a tracked descendant.
        tracked_targets = tracked | {
            parent.as_posix() for name in tracked for parent in Path(name).parents
        }
    errors: list[str] = []
    anchors: dict[Path, set[str]] = {}
    for name in sorted(documents):
        path = _local_path(root, name)
        if path is not None and path.is_file():
            durable = name == "README.md" or (
                name.startswith("docs/")
                and not name.startswith(("docs/archive/", "docs/sprints/"))
            )
            errors.extend(
                _link_errors(root, path, tracked_targets, anchors, durable=durable)
            )
    return errors


def _latest_sprint_link_error(root: Path, name: str) -> str | None:
    index = root / "docs/index.md"
    if not index.is_file():
        return "docs/index.md:1: missing documentation index for sprint history"
    text = index.read_text()
    section: list[tuple[int, str]] = []
    in_history = False
    for number, line in _lines(text):
        if re.match(r"^#{1,2}\s", line):
            if in_history:
                break
            in_history = line.strip() == "## Sprint history and provenance"
            continue
        if in_history:
            section.append((number, line))
    expected = (root / name).resolve()
    section_lines = dict(section)
    targets = [
        target
        for number, target in _link_targets(section)
        if not re.match(r"^ {0,3}\[[^]\n]+\]:", section_lines[number])
    ]
    section_text = "\n".join(line for _, line in section)
    labels = {
        match.group(1).casefold()
        for match in re.finditer(r"\[[^]\n]+\]\[([^]\n]+)\]", section_text)
    }
    for match in _REFERENCE.finditer("\n".join(line for _, line in _lines(text))):
        label = re.match(r"^ {0,3}\[([^]\n]+)\]:", match.group())
        if label and label.group(1).casefold() in labels:
            targets.append(match.group(1))
    for target in targets:
        parts = urlsplit(target.strip("<>"))
        if parts.scheme or parts.netloc or not parts.path:
            continue
        if (index.parent / unquote(parts.path)).resolve() == expected:
            return None
    return f"docs/index.md:1: latest registered sprint is not linked from sprint history: {name}"


def check_docs(root: Path) -> tuple[str, ...]:
    """Check the reviewed catalog and links in the repository's Markdown."""
    root = root.resolve()
    catalog = root / "docs/catalog.toml"
    if not catalog.is_file():
        return ("docs/catalog.toml:1: missing document catalog",)
    try:
        raw_data: object = tomllib.loads(catalog.read_text())
    except tomllib.TOMLDecodeError as error:
        return (f"docs/catalog.toml:1: {error}",)
    data = _string_keyed_record(raw_data)
    if data is None:
        return ("docs/catalog.toml:1: catalog root must be a table",)
    records = data.get("document", [])
    if not _object_list(records):
        return ("docs/catalog.toml:1: document must be an array of tables",)
    errors: list[str] = []
    try:
        _size_policy(data)
    except ValueError as error:
        errors.append(f"docs/catalog.toml:1: {error}")
    ids: dict[str, tuple[str, tuple[str, ...]]] = {}
    paths: set[str] = set()
    current: dict[str, str] = {}
    latest_sprint: tuple[date, str] | None = None
    for raw_record in records:
        record = _string_keyed_record(raw_record)
        required: dict[str, str] = {}
        if record is not None:
            for key in ("id", "path", "kind", "topic", "status"):
                value = record.get(key)
                if _exact_string(value) and value:
                    required[key] = value
        if record is None or len(required) != 5:
            errors.append("docs/catalog.toml:1: incomplete document record")
            continue
        identifier, name = required["id"], required["path"]
        kind, status, topic = required["kind"], required["status"], required["topic"]
        week_start = record.get("week_start")
        if kind == "sprint" and _exact_string(week_start):
            try:
                sprint_date = date.fromisoformat(week_start)
            except ValueError:
                pass
            else:
                if sprint_date.weekday() == 6 and sprint_date.isoformat() == week_start:
                    candidate = (sprint_date, name)
                    if latest_sprint is None or candidate > latest_sprint:
                        latest_sprint = candidate
        if identifier in ids or name in paths:
            errors.append(
                f"docs/catalog.toml:1: duplicate document identity/path: {identifier}"
            )
        paths.add(name)
        supersedes: tuple[str, ...]
        raw_supersedes = record.get("supersedes", [])
        if _exact_string(raw_supersedes):
            supersedes = (raw_supersedes,)
        else:
            parsed_supersedes = _string_list(raw_supersedes)
            if parsed_supersedes is None:
                errors.append(f"docs/catalog.toml:1: invalid supersedes: {identifier}")
                supersedes = ()
            else:
                supersedes = parsed_supersedes
        ids[identifier] = (name, supersedes)
        if status not in _STATUSES:
            errors.append(f"docs/catalog.toml:1: invalid status: {identifier}")
        if kind == "research" and status == "current":
            if topic in current:
                errors.append(
                    f"docs/catalog.toml:1: multiple current research papers: {topic}"
                )
            current[topic] = identifier
        path = _local_path(root, name)
        if path is None or not path.is_file():
            errors.append(f"docs/catalog.toml:1: missing or foreign document: {name}")
            continue
        if (
            kind in {"checkpoint", "sprint", "sprint-topic"}
            and "provenance" not in path.read_text().lower()
        ):
            errors.append(f"{name}:1: missing provenance section")
        if kind in {"sprint", "sprint-topic"}:
            sprint_errors = _sprint_errors(
                name, kind, record.get("week_start"), path.read_text()
            )
            errors.extend(sprint_errors)
            week_start = record.get("week_start")
            if kind == "sprint" and not sprint_errors and _exact_string(week_start):
                start = date.fromisoformat(week_start)
                if refresh_index(path.parent, start, check=True):
                    errors.append(
                        f"{name}:1: generated sprint topic links/counts are stale"
                    )
    if latest_sprint is not None:
        link_error = _latest_sprint_link_error(root, latest_sprint[1])
        if link_error is not None:
            errors.append(link_error)
    # Iterative traversal also detects cycles without imposing a recursion limit.
    complete: set[str] = set()
    for identifier in ids:
        pending = [(identifier, False)]
        active: set[str] = set()
        while pending:
            item, expanded = pending.pop()
            if expanded:
                active.discard(item)
                complete.add(item)
            elif item not in ids:
                errors.append(
                    f"docs/catalog.toml:1: unknown superseded document: {item}"
                )
            elif item in active:
                errors.append(f"docs/catalog.toml:1: supersession cycle: {item}")
            elif item not in complete:
                active.add(item)
                pending.append((item, True))
                pending.extend((child, False) for child in ids[item][1])
    required_paths = {
        path.relative_to(root).as_posix()
        for path in (root / "docs").rglob("*.md")
        if "archive" not in path.relative_to(root / "docs").parts
    }
    try:
        tracked = _tracked(root)
    except subprocess.CalledProcessError:
        return (
            "docs/catalog.toml:1: could not read the Git index for link validation",
        )
    required_paths.update(
        name
        for name in tracked or ()
        if name.startswith("results/")
        and name.endswith(".md")
        and (root / name).exists()
    )
    errors.extend(
        f"{name}:1: maintained document is not catalogued"
        for name in sorted(required_paths - paths)
    )
    parsed_allowed = _string_list(data.get("retained_fixture", []))
    if parsed_allowed is None:
        errors.append("docs/catalog.toml:1: retained_fixture must be a list of paths")
        allowed: tuple[str, ...] = ()
    else:
        allowed = parsed_allowed
    errors.extend(
        f"{name}:1: tracked raw result payload must be an explicit retained fixture"
        for name in sorted(tracked or ())
        if name.startswith("results/")
        and Path(name).suffix in _RAW
        and (root / name).exists()
        and name not in allowed
    )
    errors.extend(_repository_link_errors(root, paths, tracked))
    if (root / "src/number_compiler/api/cli_requests.py").is_file():
        from devtools.checks.cli_docs import check_cli_docs

        errors.extend(check_cli_docs(root))
    return tuple(sorted(set(errors)))


_SIZE_POLICY_KEYS = frozenset(
    {
        "version",
        "readme",
        "index",
        "architecture",
        "development_index",
        "ledger",
        "release_status",
        "guide",
    }
)


def _size_policy(
    data: dict[str, object], *, legacy: bool = False
) -> dict[str, int] | None:
    raw = data.get("size_policy")
    if raw is None and legacy:
        return None
    record = _string_keyed_record(raw)
    if record is None or record.keys() != _SIZE_POLICY_KEYS:
        raise ValueError("missing or invalid versioned size policy")
    if any(type(v) is not int or v <= 0 for v in record.values()):
        raise ValueError("size policy requires positive integer ceilings")
    policy = {k: int(v) for k, v in record.items() if isinstance(v, int)}
    if policy["version"] != 1:
        raise ValueError("unsupported size policy version")
    return policy


def _ceiling(name: str, kind: str, policy: dict[str, int]) -> int | None:
    """Return the catalog-owned soft ceiling for this document role."""
    special = {
        "README.md": "readme",
        "docs/index.md": "index",
        "docs/architecture.md": "architecture",
        "docs/development.md": "development_index",
        "docs/proved-to-production.md": "ledger",
        "docs/release-status.md": "release_status",
    }
    if name in special:
        return policy[special[name]]
    if kind == "architecture":
        return policy["architecture"]
    if name == "docs/cli.md" or kind in {"guide", "proof"}:
        return policy["guide"]
    return None


def size_changes(
    before: dict[str, tuple[str, str]],
    after: dict[str, tuple[str, str]],
    *,
    policy: dict[str, int],
    reviewed: bool = False,
) -> tuple[str, ...]:
    """Check changed catalog roles; count all lines conservatively, including generated text."""
    errors: list[str] = []
    for name, (kind, text) in after.items():
        limit = _ceiling(name, kind, policy)
        if limit is None:
            continue
        old = len(before.get(name, (kind, ""))[1].splitlines())
        new = len(text.splitlines())
        if new <= old:
            continue
        crosses = old <= limit < new
        grandfathered_growth = old > limit
        large = new - old > 100 or (old > 0 and (new - old) * 10 > old)
        if crosses or grandfathered_growth or large:
            reason = f"{name}: {old} -> {new} lines (ceiling {limit})"
            if reviewed:
                print("docs structural review: " + reason)
            else:
                errors.append(reason + "; require explicit structural review")
    return tuple(errors)


def _verified_cli_blocks(root: Path, revision: str) -> tuple[str, ...] | None:
    """Regenerate tables using only the specified revision's tracked source."""
    with tempfile.TemporaryDirectory(prefix="docs-cli-check-") as scratch:
        folder = Path(scratch)
        index_env = dict(
            os.environ, GIT_INDEX_FILE=str(folder / "index"), GIT_NO_REPLACE_OBJECTS="1"
        )
        try:
            for command in (
                ("git", "read-tree", revision),
                ("git", "checkout-index", "--all", "--prefix=" + str(folder) + os.sep),
            ):
                subprocess.run(
                    command, cwd=root, env=index_env, check=True, capture_output=True
                )
            env = dict(os.environ, PYTHONPATH="src:.", PYTHONDONTWRITEBYTECODE="1")
            from devtools.checks.process_guard import run_guarded

            output = folder / "generated.log"
            result = run_guarded(
                (
                    sys.executable,
                    "-B",
                    str(Path(__file__).with_name("generated_cli_blocks.py")),
                    "--worker",
                ),
                cwd=folder,
                environment=env,
                output=output,
                lock_path=folder / "worker.lock",
                timeout=30,
            )
            if result.outcome != "completed" or not result.cleanup_confirmed:
                return None
            data = json.loads(output.read_bytes())
            if _object_list(data) and all(isinstance(item, str) for item in data):
                return tuple(str(item) for item in data)
        except (OSError, subprocess.SubprocessError, ValueError):
            return None
    return None


def check_landing_sizes(
    root: Path, base: str, candidate: str, review: str = ""
) -> tuple[str, ...]:
    """Check the exact Git trees used for landing, never ambient working-tree contents."""

    # Resolve both revisions once. Disable replacement objects for every Git
    # query so the tree inventories and the batch reader share one identity.
    environment = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1")

    def git(*args: str) -> str:
        return subprocess.check_output(
            ("git", *args), cwd=root, env=environment, text=True
        )

    def commit(revision: str) -> str:
        value = git(
            "rev-parse", "--verify", "--end-of-options", revision + "^{commit}"
        ).strip()
        if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", value):
            raise ValueError("invalid Git revision identity")
        return value

    def tree(revision: str) -> dict[str, tuple[str, str]]:
        # Stream Git output into a temporary file before bounded parsing.
        with tempfile.TemporaryFile() as output:
            subprocess.run(
                ("git", "ls-tree", "-r", "-z", "--full-tree", revision),
                cwd=root,
                env=environment,
                stdout=output,
                stderr=subprocess.PIPE,
                check=True,
                timeout=60,
            )
            if output.tell() > 64 * 1024 * 1024:
                raise ValueError("documentation Git tree inventory is too large")
            output.seek(0)
            raw = output.read()
        records = raw.split(b"\0")
        if records[-1] != b"" or len(records) > 200_001:
            raise ValueError("invalid documentation Git tree inventory")
        entries: dict[str, tuple[str, str]] = {}
        for record in records[:-1]:
            metadata, separator, raw_path = record.partition(b"\t")
            fields = metadata.split(b" ")
            if not separator or len(fields) != 3 or not raw_path:
                raise ValueError("malformed documentation Git tree entry")
            mode, kind, oid = fields
            if not re.fullmatch(rb"[0-9a-f]{40}|[0-9a-f]{64}", oid):
                raise ValueError("malformed documentation Git object identity")
            name = os.fsdecode(raw_path)
            if name in entries:
                raise ValueError("duplicate documentation Git path")
            entries[name] = (
                os.fsdecode(mode) + " " + os.fsdecode(kind),
                oid.decode("ascii"),
            )
        return entries

    from verified_tooling.git_support.git_snapshot import read_objects

    old_commit, new_commit = commit(base), commit(candidate)
    inventories = (tree(old_commit), tree(new_commit))

    def blob_oid(inventory: dict[str, tuple[str, str]], name: str) -> str:
        entry = inventory.get(name)
        if entry is None or entry[0] not in {"100644 blob", "100755 blob"}:
            raise ValueError(f"missing or nonregular documented Git path: {name}")
        return entry[1]

    catalog_oids = [
        blob_oid(inventory, "docs/catalog.toml") for inventory in inventories
    ]
    catalog_bytes = read_objects(
        root,
        catalog_oids,
        "blob",
        max_object_bytes=8 * 1024**2,
        max_total_bytes=16 * 1024**2,
    )
    catalogs = [tomllib.loads(item.decode("utf-8")) for item in catalog_bytes]
    names_by_tree: list[dict[str, str]] = []
    for data in catalogs:
        names: dict[str, str] = {}
        records = data.get("document")
        if not _object_list(records):
            raise ValueError("invalid documentation catalog")
        for raw in records:
            record = _string_keyed_record(raw)
            if record is None:
                raise ValueError("invalid documentation catalog record")
            name, kind = record.get("path"), record.get("kind")
            if not isinstance(name, str) or not isinstance(kind, str):
                raise ValueError("invalid documentation catalog role")
            names[name] = kind
        names.setdefault("README.md", "index")
        names_by_tree.append(names)
    requests = [
        (name, kind, blob_oid(inventory, name))
        for inventory, names in zip(inventories, names_by_tree, strict=True)
        for name, kind in names.items()
    ]
    contents = read_objects(
        root,
        [item[2] for item in requests],
        "blob",
        max_object_bytes=16 * 1024**2,
        max_total_bytes=128 * 1024**2,
    )
    collected: list[dict[str, tuple[str, str]]] = [{}, {}]
    split = len(names_by_tree[0])
    for index, ((name, kind, _oid), payload) in enumerate(
        zip(requests, contents, strict=True)
    ):
        text = payload.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        collected[int(index >= split)][name] = (kind, text)
    old, new = collected
    old_policy = _size_policy(catalogs[0], legacy=True)
    new_policy = _size_policy(catalogs[1])
    old_has_policy = "size_policy" in catalogs[0]
    assert new_policy is not None
    prior_policy = old_policy if old_policy is not None else new_policy
    if (
        old.get("docs/cli.md") != new.get("docs/cli.md")
        and "docs/cli.md" in old
        and "docs/cli.md" in new
    ):
        old_blocks = _verified_cli_blocks(root, old_commit)
        new_blocks = _verified_cli_blocks(root, new_commit)
        if old_blocks is not None and new_blocks is not None:
            for catalog_data, blocks in ((old, old_blocks), (new, new_blocks)):
                kind, text = catalog_data["docs/cli.md"]
                for block in blocks:
                    if text.count(block) == 1:
                        text = text.replace(block, "", 1)
                catalog_data["docs/cli.md"] = (kind, text)
    changed = {name: item for name, item in new.items() if old.get(name) != item}
    subjects = git("log", "--format=%s", old_commit + ".." + new_commit).splitlines()
    scope_approved = any(
        re.match(r"^docs\(docs-refactor\)(?:!)?: \S", subject) for subject in subjects
    )
    approved = len(review.strip()) >= 20
    if review.strip() and len(review.strip()) < 20:
        raise ValueError("structural review must explain the change")
    if review.strip():
        print("docs structural review: " + review.strip())
    changed_roles = {
        name: (old[name][0], item[0])
        for name, item in new.items()
        if name in old
        and old[name][0] != item[0]
        and _ceiling(name, old[name][0], prior_policy)
        != _ceiling(name, item[0], new_policy)
    }
    policy_changed = (
        not old_has_policy or old_policy != new_policy or bool(changed_roles)
    )
    if policy_changed:
        description = (
            f"size policy: {old_policy} -> {new_policy}; changed roles: {changed_roles}"
        )
        if not scope_approved or len(review.strip()) < 20:
            return (
                description
                + "; require docs(docs-refactor) and explicit structural review",
            )
        print("docs structural review: " + description)
    return size_changes(old, changed, reviewed=approved, policy=new_policy)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=repository_root())
    args = parser.parse_args()
    errors = check_docs(args.root)
    for error in errors:
        print(error)
    if not errors:
        print("Documentation index and local links passed")
    return int(bool(errors))


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))

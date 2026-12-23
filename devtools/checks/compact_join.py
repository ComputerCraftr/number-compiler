"""Archive the exact joined evidence graph, with one object per unique payload."""

from __future__ import annotations

import gzip
import json
import subprocess
from pathlib import Path
from typing import Any

from devtools.checks.durable_receipts import (
    DurableArchive,
    require_durable_receipt_root,
)
from devtools.checks.portable_release_join import digest, origin_path, read_safe, verify

LIMIT = 256 * 1024**2
TOTAL = 2 * 1024**3
MAX_OBJECTS = 16384


def dump(x: object) -> bytes:
    return (json.dumps(x, indent=2) + "\n").encode()


def pack(
    repo: Path, root: Path, out: Path, join: str, pins: tuple[str, str, str]
) -> str:
    out = require_durable_receipt_root(out, repo)
    if out.exists():
        raise ValueError("nonempty destination")
    checked = verify(root, join, *pins)
    source = checked["source"]

    def tree(path: str) -> str:
        return subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", source["git_commit"] + ":" + path],
            text=True,
        ).strip()

    if tree("") != source["git_tree"]:
        raise ValueError("source tree mismatch")
    trees = {p: tree(p) for p in ["src", "devtools", "tests", "proofs"]}
    with DurableArchive(out, repo) as sink:
        written: dict[str, str] = {}
        total = 0

        def put(b: bytes) -> str:
            nonlocal total
            if len(b) > LIMIT:
                raise ValueError("oversized artifact")
            ident = digest(b)
            if ident not in written:
                total += len(b)
                if total > TOTAL or len(written) >= MAX_OBJECTS:
                    raise ValueError("archive inventory exceeds budget")
                buf = gzip.compress(b, compresslevel=6, mtime=0)
                sink.write("objects/" + ident, buf)
                written[ident] = digest(buf)
            return ident

        def record(x: object) -> str:
            return put(dump(x))

        index: dict[str, Any] = {
            "schema": 2,
            "source": source,
            "trees": trees,
            "join": join,
            "lanes": {},
        }
        for kind in ["python", "proof", "join"]:
            name = (
                checked[kind + "_receipt"] if kind != "join" else Path(join).parent.name
            )
            prefix = "runs/" + name + "/"
            raw = read_safe(root, prefix + "manifest.json")
            doc = json.loads(raw)
            if dump(doc) != raw:
                raise ValueError("unsupported manifest encoding")
            entries: dict[str, str] = {}
            origin_id = None
            if kind != "join":
                origin_raw = read_safe(root, origin_path(root, name))
                origin_id = put(origin_raw)
                artifacts = json.loads(origin_raw)["validation"]["artifacts"]
                for item in artifacts:
                    key = item["path"]
                    path = Path(key)
                    if (
                        key in entries
                        or path.suffix
                        not in {".log", ".json", ".jsonl", ".xml", ".whl"}
                        or {
                            "environment",
                            ".git",
                            "site-packages",
                            "clone",
                            ".venv",
                            "venv",
                            "__pycache__",
                            ".pytest_cache",
                            ".ruff_cache",
                            "node_modules",
                        }
                        & set(path.parts)
                        or "manifest.json" == key
                    ):
                        raise ValueError("unclassified artifact " + key)
                    b = read_safe(root, prefix + key)
                    if digest(b) != item["sha256"]:
                        raise ValueError("changed artifact")
                    entries[key] = put(b)
                if kind == "python":
                    seal = json.loads(
                        read_safe(root, prefix + "bounded/release-seal.json")
                    )
                    for ref in seal["artifacts"]:
                        if entries.get(ref["path"]) != ref["sha256"]:
                            raise ValueError("missing shard artifact " + ref["path"])
            steps = doc["steps"]
            doc["steps"] = None
            context = record(
                {
                    "trees": trees,
                    "tools": doc["tool_versions"],
                    "policy": doc["limits"],
                    "environment": {
                        "command": doc["command"],
                        "mode": doc["evidence_mode"],
                    },
                    "wheels": {k: v for k, v in entries.items() if k.endswith(".whl")},
                }
            )
            ordered: list[list[str]] = []
            for step in steps:
                label = step["name"]
                log = label + ".log"
                if "/" in label or label in (".", ".."):
                    raise ValueError("unsafe step name")
                if (root / prefix / log).is_file() and log not in entries:
                    entries[log] = put(read_safe(root, prefix + log))
                payload = record(step)
                obj = record(
                    {
                        "payload": payload,
                        "context": context,
                        "log": entries.get(log),
                        "gzip_log_sha256": written.get(entries.get(log, "")),
                    }
                )
                ordered.append([label, obj, step["outcome"]])
            index["lanes"][kind] = {
                "id": name,
                "metadata": record(doc),
                "manifest_sha256": digest(raw),
                "origin": origin_id,
                "ordered": ordered,
                "artifacts": record(entries),
                "coverage": [s[1] for s in ordered if s[0] == "bounded-shard-coverage"],
            }
        if verify(root, join, *pins) != checked:
            raise ValueError("join changed")
        seal = dump(index)
        sink.write("index.json", seal)
        return digest(seal)


def restore(
    repo: Path, root: Path, out: Path, pin: str, pins: tuple[str, str, str]
) -> dict[str, Any]:
    out = require_durable_receipt_root(out, repo)
    if out.exists():
        raise ValueError("destination exists")
    data = read_safe(root, "index.json")
    if digest(data) != pin or len(data) > LIMIT:
        raise ValueError("untrusted index")
    index = json.loads(data)
    if index["schema"] != 2 or set(index["lanes"]) != {"join", "python", "proof"}:
        raise ValueError("incomplete lanes")
    with DurableArchive(out, repo) as sink:
        total = 0

        def get(ident: str) -> bytes:
            nonlocal total
            if len(ident) != 64 or any(x not in "0123456789abcdef" for x in ident):
                raise ValueError("bad digest")
            import io

            with gzip.GzipFile(
                fileobj=io.BytesIO(read_safe(root, "objects/" + ident))
            ) as f:
                raw = f.read(LIMIT + 1)
            total += len(raw)
            if len(raw) > LIMIT or total > TOTAL or digest(raw) != ident:
                raise ValueError("invalid object")
            return raw

        for lane in index["lanes"].values():
            name = lane["id"]
            prefix = "runs/" + name + "/"
            if lane["origin"]:
                sink.write("origins/" + name + ".json", get(lane["origin"]))
            doc = json.loads(get(lane["metadata"]))
            doc["steps"] = []
            for label, key, status in lane["ordered"]:
                ref = json.loads(get(key))
                step = json.loads(get(ref["payload"]))
                if json.loads(get(ref["context"]))["trees"] != index["trees"]:
                    raise ValueError("tree mismatch")
                if step["name"] != label or step["outcome"] != status:
                    raise ValueError("wrong step")
                if (
                    ref["log"] is not None
                    and digest(read_safe(root, "objects/" + ref["log"]))
                    != ref["gzip_log_sha256"]
                ):
                    raise ValueError("log changed")
                doc["steps"].append(step)
            raw = dump(doc)
            if digest(raw) != lane["manifest_sha256"]:
                raise ValueError("manifest changed")
            sink.write(prefix + "manifest.json", raw)
            for rel, obj in json.loads(get(lane["artifacts"])).items():
                sink.write(prefix + rel, get(obj))
        return verify(out, index["join"], *pins)

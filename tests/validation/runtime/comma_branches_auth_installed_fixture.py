"""Check installed branch reads against isolated mutated export resources."""

import contextlib
import io
import json
import tempfile
from importlib.resources import files
from pathlib import Path
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.sequences.comma import indexed_source_cycle
from number_compiler.sequences.comma import source_cycle_store as store
from number_compiler.sequences.comma.source_cycle_index import (
    INDEX_ASSET,
    decode_source_cycle_index,
)


def query() -> tuple[int, str, str]:
    stdout, stderr = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        status = main(
            ["comma-branches", "--nth", "2", "--info", "metrics", "--format", "json"],
            shared_cache=False,
        )
    return status, stdout.getvalue(), stderr.getvalue()


def reject_mutation(root: Path, message: str) -> None:
    with (
        patch.object(store, "files", return_value=root),
        patch.object(indexed_source_cycle, "files", return_value=root),
    ):
        status, output, error = query()
        assert status == 2 and not output and message in error, (status, output, error)


def check() -> None:
    status, output, error = query()
    assert status == 0 and not error
    packet = json.loads(output)
    assert packet["value"] == "0"
    execution = packet["info"]["metrics"]["execution_metrics"]
    assert "stream" not in execution
    work = execution["comma"]
    assert work["index_read_bytes"] > 0
    assert work["index_block_read_bytes"] > 0
    assert work["index_cycle_decodes"] == 1
    assert work["index_prefix_decodes"] == work["index_round_decodes"] == 0
    assert "writer_completions" not in work

    package = files("number_compiler")
    index_data = package.joinpath(INDEX_ASSET).read_bytes()
    export_data = package.joinpath(store.SOURCE_CYCLE_ASSET).read_bytes()
    admission = store.registered_source_cycle_release()
    assert admission is not None
    index = decode_source_cycle_index(index_data, admission.artifact_sha256)
    with tempfile.TemporaryDirectory(prefix="comma-branch-tamper-") as directory:
        root = Path(directory)
        index_path = root / INDEX_ASSET
        export_path = root / store.SOURCE_CYCLE_ASSET
        index_path.parent.mkdir(parents=True)
        index_path.write_bytes(bytes([index_data[0] ^ 1]) + index_data[1:])
        export_path.write_bytes(export_data)
        reject_mutation(root, "index digest")

        index_path.write_bytes(index_data)
        changed = bytearray(export_data)
        changed[index.cycle.offset] ^= 1
        export_path.write_bytes(changed)
        reject_mutation(root, "proof-bound digest")

    print("authenticated branch work and mutation guards passed")


if __name__ == "__main__":
    check()

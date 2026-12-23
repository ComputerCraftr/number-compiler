"""Prospective isolated-wheel acceptance for the closed source-cycle release.

Run inside the installed wheel's venv; an optional guarded native export
directory additionally binds installed bytes to the proof build.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from dataclasses import replace
from importlib.resources import files
from pathlib import Path
from types import MappingProxyType
from unittest.mock import patch

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

SESSION = "Comma_Source_Cycle_Release"
THEOREM = "Comma_Source_Cycle_Release.comma_source_cycle_release_checked"
ASSET = "comma_source_cycle_v4.json"
# One-based OEIS indices. The two small cuts come from the pinned b-file.
# The later cuts check both sides of the source20, N2, and N7 fork edges.
CASES = (
    (1, "20"),
    (20000, "1039404"),
    (412987859, "19999999918"),
    (412987860, "19999999999"),
    (143710993552, "6999999999963"),
    (143710993553, "6999999999999"),
    (416092964958, "19999999999918"),
    (416092964959, "20000000000000"),
)
FORKS = (
    (19_999_999_918, (19_999_999_999, 20_000_000_000), 0),
    (6_999_999_999_963, (6_999_999_999_999, 7_000_000_000_000), 0),
    (19_999_999_999_918, (19_999_999_999_999, 20_000_000_000_000), 1),
)
FIRST_STOPS = (
    (1, 20, 412987859, 10, 5, 2),
    (412987860, 19_999_999_999, 143710993552, 12, 2, 7),
    (143710993553, 6_999_999_999_999, 416092964958, 13, 1, 2),
)


def cli(*args: str, legacy: bool = False) -> subprocess.CompletedProcess[str]:
    environment = dict(os.environ)
    environment.pop("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", None)
    if legacy:
        environment["NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX"] = "0"
    return subprocess.run(
        [sys.executable, "-B", "-I", "-m", "number_compiler", "a367620", *args],
        capture_output=True,
        text=True,
        check=False,
        env=environment,
    )


def main() -> None:
    os.environ.pop("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", None)
    if len(sys.argv) not in (1, 2):
        raise ValueError("expected at most one native source-cycle export directory")
    asset = files("number_compiler").joinpath("kernels", ASSET)
    installed = Path(str(asset))
    original = installed.read_bytes()
    if len(sys.argv) == 2:
        export_root = Path(sys.argv[1]).resolve(strict=True)
        if not export_root.is_dir():
            raise ValueError("native source-cycle export root is not a directory")
        candidates = tuple(sorted(export_root.rglob("comma/source-cycle-v4.json")))
        if len(candidates) != 1 or not candidates[0].is_file():
            raise ValueError("native source-cycle export is absent or duplicated")
        if candidates[0].read_bytes() != original:
            raise ValueError("installed source-cycle asset differs from native export")
    digest = hashlib.sha256(original).hexdigest()
    envelope = string_keyed_mapping(json.loads(original))
    assert envelope is not None and tuple(envelope) == (
        "schema",
        "cycle",
        "recipes",
        "prefix",
    )
    recipes = string_keyed_mapping(envelope["recipes"])
    assert recipes is not None and tuple(recipes) == ("schema", "rounds")
    assert recipes["schema"] == "comma-round-recipes-compact-v1"
    rounds = recipes["rounds"]
    assert is_object_list(rounds) and rounds
    for row in rounds:
        assert is_object_list(row) and len(row) == 3
        phase, programs, cross_offset = row
        assert type(phase) is int and 0 <= phase < 924
        assert is_object_list(programs) and 1 <= len(programs) <= 9
        assert cross_offset is None or (
            type(cross_offset) is int and 0 <= cross_offset <= 98
        )

    metadata = cli(
        "--nth", "1", "--no-value", "--info", "safety.certificate", "--format", "json"
    )
    if metadata.returncode:
        raise AssertionError(f"source-cycle metadata refused: {metadata.stderr}")
    status = json.loads(metadata.stdout)
    certificate = status["info"]["safety.certificate"]
    assert status["index_unit"] == "oeis_index"
    assert status["value"] is None
    assert certificate["certificate_report_version"] == 3
    assert {
        "certified_max_index",
        "global_release_registered",
        "requested_index",
    }.isdisjoint(certificate)
    assert certificate["runtime_verified"] is False
    assert certificate["isabelle_instance_checked"] is True
    assert certificate["proof_session_id"] == SESSION
    assert certificate["proof_theorem_id"] == THEOREM
    assert certificate["certificate_sha256"] == digest
    assert certificate["coverage"] == "all_positive_indices"
    compact_metadata = cli(
        "--nth-power10",
        "0",
        "--no-value",
        "--info",
        "safety.certificate",
        "--format",
        "json",
    )
    assert compact_metadata.returncode == 0, compact_metadata.stderr
    compact_status = json.loads(compact_metadata.stdout)
    assert compact_status["index"] == {"encoding": "power10", "exponent": 0}
    assert compact_status["value"] is None

    admission_only = cli(
        "--nth", "1", "--no-value", "--info", "metrics", "--format", "json"
    )
    assert admission_only.returncode == 0, admission_only.stderr
    initial = json.loads(admission_only.stdout)["info"]["metrics"]
    assert initial["schema_version"] == 9
    assert "comma" not in initial["execution_metrics"]
    origin_metrics = cli(
        "--nth", "412987860", "--no-value", "--info", "metrics", "--format", "json"
    )
    assert origin_metrics.returncode == 0, origin_metrics.stderr
    assert (
        "comma"
        not in json.loads(origin_metrics.stdout)["info"]["metrics"]["execution_metrics"]
    )
    for index, decoded_rounds in ((1, 0), (20000, 2), (412987860, 1)):
        rendered = cli("--nth", str(index), "--info", "metrics")
        assert rendered.returncode == 0, rendered.stderr
        assert rendered.stdout.strip() == dict(CASES)[index]
        work = json.loads(rendered.stderr)["metrics"]["execution_metrics"]["comma"]
        assert 0 < work["index_block_read_bytes"] < 4000
        assert work["index_round_decodes"] == decoded_rounds
        assert work["index_cycle_decodes"] == work["index_shared_block_hits"] == 0
        assert work["writer_completions"] == 1

    legacy = cli("--nth", "412987860", "--info", "metrics", legacy=True)
    assert legacy.returncode == 0, legacy.stderr
    assert legacy.stdout.strip() == dict(CASES)[412987860]
    legacy_work = json.loads(legacy.stderr)["metrics"]["execution_metrics"]["comma"]
    assert legacy_work["index_round_decodes"] == 6
    assert legacy_work["index_cycle_decodes"] == 0
    assert legacy_work["index_shared_block_hits"] == 0
    assert legacy_work["writer_completions"] == 1

    from number_compiler.resources.metric_keys import comma as keys
    from number_compiler.sequences.comma import indexed_source_cycle
    from number_compiler.sequences.comma import source_cycle_store as store
    from number_compiler.sequences.comma.arithmetic import comma_children
    from number_compiler.sequences.comma.artifact_json import canonical_json_bytes
    from number_compiler.sequences.comma.kernel_admission import KernelInstanceAdmission
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
    from number_compiler.sequences.comma.source_cycle_index import INDEX_ASSET

    def reject(label: str, action: object, expected: type[Exception]) -> None:
        if not callable(action):
            raise TypeError("negative admission case must be callable")
        try:
            action()
        except expected:
            return
        raise AssertionError(f"{label} was admitted")

    admission = store.registered_source_cycle_release()
    assert admission is not None
    assert admission.artifact_sha256 == digest
    assert admission.instance_id == SESSION
    assert admission.theorem_id == THEOREM
    assert admission.contract_id == "comma-source-cycle-release-v4"
    assert admission.scope == "kernel-release"
    assert admission.claims == frozenset(
        {
            "authenticated-source-cycle-and-ordered-choices",
            "global-decimal-roots-have-infinite-path-iff-20",
            "all-source20-infinite-paths-agree-at-every-index",
            "positive-infinite-start-is-at-least-20",
            "source20-first-child-19999999999-at-path-index-412987859",
            "exact-source-first-hit-and-elapsed-steps",
            "checked-integer-programs-and-exact-prefix-cuts",
        }
    )
    decoded = store.decode_source_cycle_release(
        original, digest, charge_work=lambda _: None
    )
    assert decoded.artifact_sha256 == digest
    assert len(decoded.cycle.rows) == 314
    assert len(decoded.descriptors) == 314
    assert len(decoded.prelude) == 6
    assert len(decoded.prefix.sectors) == 27
    for row, (source, children, selected) in zip(
        decoded.cycle.rows[:2], FORKS[1:], strict=True
    ):
        assert comma_children(source) == children
        assert row.selected == ("N", "Z")[selected]
    assert comma_children(FORKS[0][0]) == FORKS[0][1]

    # The absent registry must refuse without consulting package resources.
    empty_releases: dict[str, KernelInstanceAdmission] = {}
    with (
        patch.object(store, "_CYCLE_RELEASES", MappingProxyType(empty_releases)),
        patch.object(store, "files", side_effect=AssertionError("opened package data")),
        patch.object(
            indexed_source_cycle,
            "files",
            side_effect=AssertionError("opened indexed package data"),
        ),
    ):
        assert store.registered_source_cycle_release() is None
        reject(
            "empty registry",
            lambda: store.load_registered_source_cycle(charge_work=lambda _: None),
            PermissionError,
        )

    wrong_theorem = replace(admission, theorem_id=THEOREM + ".wrong")
    with patch.object(
        store, "_CYCLE_RELEASES", MappingProxyType({digest: wrong_theorem})
    ):
        reject("wrong theorem", store.registered_source_cycle_release, PermissionError)
    wrong_digest = "0" * 64 if digest != "0" * 64 else "1" * 64
    with patch.object(
        store, "_CYCLE_RELEASES", MappingProxyType({wrong_digest: admission})
    ):
        reject(
            "wrong registry digest",
            store.registered_source_cycle_release,
            PermissionError,
        )
    reject(
        "wrong payload digest",
        lambda: store.decode_source_cycle_release(
            original, wrong_digest, charge_work=lambda _: None
        ),
        PermissionError,
    )
    noncanonical = original + b" "
    reject(
        "noncanonical bytes",
        lambda: store.decode_source_cycle_release(
            noncanonical,
            hashlib.sha256(noncanonical).hexdigest(),
            charge_work=lambda _: None,
        ),
        ValueError,
    )

    invalid_recipe = json.loads(original)
    invalid_recipe["recipes"]["rounds"][0][2] = []
    invalid_recipe_bytes = canonical_json_bytes(invalid_recipe, sort_keys=False)
    reject(
        "invalid compact recipe",
        lambda: store.decode_source_cycle_release(
            invalid_recipe_bytes,
            hashlib.sha256(invalid_recipe_bytes).hexdigest(),
            charge_work=lambda _: None,
        ),
        ValueError,
    )

    for index, expected in CASES:
        human = cli("--nth", str(index))
        assert human.returncode == 0, (index, human.stderr)
        assert human.stdout.strip() == expected, index
        structured = cli("--nth", str(index), "--format", "json")
        assert structured.returncode == 0, (index, structured.stderr)
        packet = json.loads(structured.stdout)
        assert packet["index"] == index
        assert packet["value"] == expected

    for index, rounds in ((1, 0), (20000, 2), (412987860, 1)):
        term = RankFreeCommaTerm(index, shared_cache=False)
        try:
            assert term.materialize() == int(dict(CASES)[index])
            counters = term.ledger.counters
            assert counters.get(keys.COMMA_INDEX_ROUND_DECODES, 0) == rounds
            assert counters.get(keys.COMMA_INDEX_CYCLE_DECODES, 0) == 0
            assert counters[keys.COMMA_INDEX_BLOCK_READ_BYTES] < 4000
        finally:
            term.close()

    for (initial, source, stop, exponent, decades, digit), (endpoint, _, _) in zip(
        FIRST_STOPS, FORKS, strict=True
    ):
        clock = cli("--nth", str(stop), "--info", "temporal.clock", "--format", "json")
        assert clock.returncode == 0, clock.stderr
        fields = json.loads(clock.stdout)["info"]["temporal.clock"]["value"]
        assert fields["represented_transitions"] == stop - 1
        assert fields["writer_source"] == source
        assert fields["writer_first_stop"] == endpoint
        assert (
            fields["writer_cut_steps"] == fields["writer_stop_steps"] == stop - initial
        )
        assert fields["writer_stop_exponent"] == exponent
        assert fields["writer_elapsed_decades"] == decades
        assert fields["writer_fork_digit"] == digit

    # Run every negative in a fresh process to exclude cached admission. Restore
    # the installed resource even if the subprocess or assertion fails.
    try:
        installed.write_bytes(original + b" ")
        assert cli("--nth", "1").returncode != 0, "tampered artifact was admitted"
        installed.unlink()
        missing_metadata = cli(
            "--nth",
            "1",
            "--no-value",
            "--info",
            "safety.certificate",
            "--format",
            "json",
        )
        assert missing_metadata.returncode == 0, missing_metadata.stderr
        assert json.loads(missing_metadata.stdout) == status
        assert cli("--nth", "1").returncode != 0, "missing artifact was admitted"
    finally:
        installed.write_bytes(original)

    index_asset = Path(str(files("number_compiler").joinpath(INDEX_ASSET)))
    index_data = index_asset.read_bytes()
    try:
        index_asset.write_bytes(index_data[:-1] + bytes((index_data[-1] ^ 1,)))
        assert cli("--nth", "1").returncode != 0, "tampered index was admitted"
        index_asset.unlink()
        assert cli("--nth", "1").returncode != 0, "missing index was admitted"
    finally:
        index_asset.write_bytes(index_data)


if __name__ == "__main__":
    main()

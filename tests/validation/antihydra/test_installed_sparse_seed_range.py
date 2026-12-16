"""Full sorted seed digest from independent depth-62 survivors continued literally."""

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command, installed_interpreter


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_sparse_seed_range_installed(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    command = console_command(
        installed_interpreter(mode),
        "antihydra",
        "--nth",
        "66",
        "--no-value",
        "--seed-bits",
        "44",
        "--info",
        "safety.seed-range",
        "--format",
        "json",
    )
    refused = subprocess.run(
        command,
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=False,
    )
    assert refused.returncode == 2
    refusal = json.loads(refused.stdout)
    assert refusal["status"] == "budget_exhausted"
    assert "--max-output-bits" in refusal["error"]["message"]
    assert "value" not in refusal and "info" not in refusal
    one_short = subprocess.run(
        [*command, "--max-output-bits", "6869939"],
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=False,
    )
    assert one_short.returncode == 2
    assert json.loads(one_short.stdout)["status"] == "budget_exhausted"
    result = subprocess.run(
        [*command, "--max-output-bits", "6869940"],
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    packet = json.loads(result.stdout)["info"]["safety.seed-range"]
    assert packet["positive_count"] == len(packet["seeds"]) == 156135
    assert packet["candidate_tests"] == 156136
    assert packet["range_nodes"] + packet["setup_branches"] <= 1_000_000
    digest = hashlib.sha256()
    for seed in packet["seeds"]:
        digest.update(f"{seed}\n".encode("ascii"))
    assert (
        digest.hexdigest()
        == "94d11360958d91d963a202be286eba194f32f0bc8af7dd8045039b72cf6b0fc6"
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_count_only_no_list_and_nearly_full_split(
    mode: Literal["pure", "native"], tmp_path: Path
) -> None:
    def query(depth: int, bits: int, name: str) -> dict[str, object]:
        command = console_command(
            installed_interpreter(mode),
            "antihydra",
            "--nth",
            str(depth),
            "--no-value",
            "--seed-bits",
            str(bits),
            "--info",
            name,
            "--format",
            "json",
        )
        process = subprocess.run(
            command,
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=20,
            check=True,
        )
        packet: dict[str, object] = json.loads(process.stdout)["info"][name]
        return packet

    counted = query(66, 44, "safety.seed-count")
    assert counted["positive_count"] == 156135 and "seeds" not in counted
    listed = query(58, 36, "safety.seed-range")
    assert listed["positive_count"] == 6011
    seeds = listed["seeds"]
    assert isinstance(seeds, list)
    rows = cast(list[int], seeds)
    assert rows[0] == 13272845 and rows[-1] == 68718205748

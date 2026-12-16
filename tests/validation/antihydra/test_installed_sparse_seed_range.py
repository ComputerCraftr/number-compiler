"""Full sorted seed digest from independent depth-62 survivors continued literally."""

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Literal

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
    assert refused.returncode == 2 and "--max-output-bits" in refused.stderr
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

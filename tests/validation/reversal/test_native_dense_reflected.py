"""Installed dense rev10 endpoint admission and exact physical fallbacks."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.installed_environment import installed_environment

pytestmark = pytest.mark.validation


def _literal(seed: int, multiplier: int, ticks: int) -> str:
    for _ in range(ticks):
        seed = multiplier * int(str(seed)[::-1])
    return str(seed)


def _installed_cli(
    python: str,
    family: str,
    seed: int | str,
    ticks: int,
    *,
    dense: bool,
    portable: bool,
    front: bool = False,
    macro: bool = False,
    macro_receipts: list[tuple[int, ...]] | None = None,
) -> tuple[dict[str, object], list[tuple[int, int, int, int, int, int]]]:
    env = dict(
        installed_environment(),
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
        NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY="1",
        NUMBER_COMPILER_ENABLE_REV10_DENSE=str(int(dense)),
        NUMBER_COMPILER_ENABLE_REV10_FRONT=str(int(front)),
        NUMBER_COMPILER_REV10_MACRO=str(int(macro)),
        NUMBER_COMPILER_REV10_CARTIER=str(int(macro)),
    )
    if portable:
        env["NUMBER_COMPILER_DENSE_PORTABLE"] = "1"
    else:
        env.pop("NUMBER_COMPILER_DENSE_PORTABLE", None)
    result = subprocess.run(
        [
            python,
            "-I",
            str(Path(__file__).with_name("installed_native_cli_fixture.py")),
            "dense",
            family,
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            "32768",
            "--max-output-bits",
            "32768",
            "--info",
            "metrics",
            "--format",
            "json",
        ],
        env=env,
        text=True,
        capture_output=True,
        check=True,
        timeout=60,
    )
    packet: dict[str, object] = json.loads(result.stdout)
    if macro_receipts is not None:
        raw = result.stderr.split("DENSE_MACRO_WORK ", 1)[1].splitlines()[0]
        macro_receipts.extend(tuple(item) for item in json.loads(raw))
    work = json.loads(result.stderr.split("DENSE_WORK ", 1)[1])
    return packet, [tuple(item) for item in work]


@pytest.mark.parametrize("family,multiplier", (("2rev10", 2), ("5rev10", 5)))
@pytest.mark.parametrize("seed", (73, 83))
def test_installed_macro_route_matches_physical_and_portable(
    family: str, multiplier: int, seed: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    ticks = 1024
    expected = _literal(seed, multiplier, ticks)
    baseline, baseline_work = _installed_cli(
        python, family, seed, ticks, dense=True, portable=False
    )
    assert baseline["value"] == expected
    assert baseline_work
    for portable in (False, True):
        packet, work = _installed_cli(
            python, family, seed, ticks, dense=True, portable=portable, macro=True
        )
        assert packet["value"] == expected
        assert {k: v for k, v in packet.items() if k != "info"} == {
            k: v for k, v in baseline.items() if k != "info"
        }
        assert work


@pytest.mark.parametrize("center", ("7", "8"))
@pytest.mark.parametrize("family,multiplier", (("2rev10", 2), ("5rev10", 5)))
def test_installed_cartier_exact_seam_and_receipt(
    center: str, family: str, multiplier: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    # 4,097 digits cross Cartier's four-times-tick threshold while staying
    # within the installed CLI's decimal-token parsing limit.
    seed = "4158" * 512 + center + "5148" * 512
    receipts: list[tuple[int, ...]] = []
    packet, work = _installed_cli(
        python,
        family,
        seed,
        1024,
        dense=True,
        portable=True,
        macro=True,
        macro_receipts=receipts,
    )
    assert packet["value"] == _literal_text(seed, multiplier, 1024)
    assert work and receipts
    # This is natural admission, not a claim that the bank hit its cap.
    assert any(row[13] > 0 and row[14] > 0 and row[15] > 0 for row in receipts)
    assert all(len(row) == 17 and row[7] <= 1 for row in receipts)
    info = cast(dict[str, object], packet["info"])
    metrics = cast(dict[str, object], info["metrics"])
    execution = cast(dict[str, object], metrics["execution_metrics"])
    construction = cast(dict[str, object], execution["construction"])
    native_work = dict(cast(list[tuple[str, int]], construction["native_reverse_work"]))
    assert native_work["native_cartier_regions"] > 0
    assert native_work["native_cartier_band_words"] > 0
    assert native_work["native_macro_bands"] > 0
    if center == "7":
        assert native_work["native_cartier_regions"] == 2
        assert native_work.get("native_macro_refusals", 0) == 0


def test_installed_reflected_cartier_suffix_exact() -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    env = dict(
        installed_environment(),
        NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY="1",
        NUMBER_COMPILER_ENABLE_REV10_DENSE="1",
        NUMBER_COMPILER_ENABLE_REV10_FRONT="0",
        NUMBER_COMPILER_REV10_MACRO="1",
        NUMBER_COMPILER_REV10_CARTIER="1",
        NUMBER_COMPILER_DENSE_PORTABLE="1",
    )
    result = subprocess.run(
        [
            python,
            "-I",
            str(Path(__file__).with_name("installed_native_cli_fixture.py")),
            "cartier-suffix",
        ],
        env=env,
        text=True,
        capture_output=True,
        check=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    assert packet["value"] == _literal_text("17" + "4158" * 1024 + "88", 2, 1024)
    assert packet["regions"] > 0 and packet["bands"] > 0


@pytest.mark.parametrize(
    ("family", "multiplier", "seed", "ticks"),
    [
        ("2rev10", 2, 73, 1024),
        ("5rev10", 5, 73, 1024),
        ("2rev10", 2, 73, 16),
        ("5rev10", 5, 73, 16),
        ("2rev10", 2, 0, 1024),
        ("5rev10", 5, 0, 1024),
    ],
)
def test_installed_dense_dispatch_and_fallback(
    family: str, multiplier: int, seed: int, ticks: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    assert Path(python).is_absolute()
    fallback, _ = _installed_cli(
        python, family, seed, ticks, dense=False, portable=False
    )
    for portable in (False, True):
        accelerated, counts = _installed_cli(
            python, family, seed, ticks, dense=True, portable=portable
        )
        assert (
            accelerated["value"]
            == fallback["value"]
            == _literal(seed, multiplier, ticks)
        )
        assert {k: v for k, v in accelerated.items() if k != "info"} == {
            k: v for k, v in fallback.items() if k != "info"
        }
        assert (sum(item[0] for item in counts) > 0) == (ticks == 1024 and seed != 0)


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("ticks", (128, 129, 130, 131, 255, 256, 257, 512))
@pytest.mark.parametrize("seed", (73, 410, 1960, 12345007890))
def test_native_dense_ports_trimming_and_clock(
    multiplier: int, ticks: int, seed: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1")
    expected = _literal(seed, multiplier, ticks)
    outputs: list[tuple[str, tuple[int | float, ...]]] = []
    for portable in ("0", "1"):
        if portable == "1":
            monkeypatch.setenv("NUMBER_COMPILER_DENSE_PORTABLE", "1")
        else:
            monkeypatch.delenv("NUMBER_COMPILER_DENSE_PORTABLE", raising=False)
        digits, work = cast(
            tuple[str, tuple[int, int, int, int, int, int, float, float]],
            native.multiply(str(seed), multiplier, ticks, 3),
        )
        assert digits == expected
        assert work[3] > 0
        outputs.append((digits, work[:6]))
    assert outputs[0] == outputs[1]


@pytest.mark.parametrize(
    ("family", "multiplier", "motif", "ticks"),
    [("2rev10", 2, "69207", 256), ("5rev10", 5, "96702", 128)],
)
@pytest.mark.parametrize("changed", (False, True))
def test_installed_source_conditioned_front(
    family: str, multiplier: int, motif: str, ticks: int, changed: bool
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    word = motif * (180 if multiplier == 5 else 240)
    if changed:
        middle = len(word) // 2
        word = word[:middle] + str((int(word[middle]) + 1) % 10) + word[middle + 1 :]
    seed = word[::-1]
    baseline, baseline_work = _installed_cli(
        python, family, seed, ticks, dense=True, portable=False
    )
    actual, front_work = _installed_cli(
        python, family, seed, ticks, dense=True, portable=False, front=True
    )
    assert (
        actual["value"] == baseline["value"] == _literal(int(seed), multiplier, ticks)
    )
    assert {k: v for k, v in actual.items() if k != "info"} == {
        k: v for k, v in baseline.items() if k != "info"
    }
    assert sum(row[1] for row in front_work) > 0
    assert sum(row[0] for row in front_work) < sum(row[0] for row in baseline_work)


@pytest.mark.parametrize("family,multiplier", (("2rev10", 2), ("5rev10", 5)))
def test_installed_unrelated_train_has_no_front_authority(
    family: str, multiplier: int
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    seed = ("35148351483" * 110)[::-1]
    ticks = 256
    packet, work = _installed_cli(
        python, family, seed, ticks, dense=True, portable=False, front=True
    )
    assert packet["value"] == _literal(int(seed), multiplier, ticks)
    assert sum(row[1] for row in work) == 0


@pytest.mark.parametrize(
    "family,multiplier,motif", (("2rev10", 2, "69207"), ("5rev10", 5, "96702"))
)
def test_source_period_with_wrong_open_inlet_refuses_front(
    family: str, multiplier: int, motif: str
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    seed = ("1" * 300 + motif * 20 + "8" * 150)[::-1]
    packet, work = _installed_cli(
        python, family, seed, 256, dense=True, portable=False, front=True
    )
    assert packet["value"] == _literal(int(seed), multiplier, 256)
    assert sum(row[2] for row in work) > 0
    assert sum(row[1] for row in work) == 0


def test_complete_dense_port_table_against_scalar_oracle(tmp_path: Path) -> None:
    import shutil

    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    source = Path(__file__).with_name("native_dense_ports.cpp")
    executable = tmp_path / "dense_ports"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-I",
            str(root / "src/number_compiler/kernels/native_reverse"),
            str(source),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    result = subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    )
    assert result.stdout.strip() == "ordered ports match independent mixed-radix oracle"


def test_complete_action_hit_preserves_ordered_ports(tmp_path: Path) -> None:
    import shutil

    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    executable = tmp_path / "rev10_action_hit"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-I",
            str(root / "src/number_compiler/kernels/native_reverse"),
            str(Path(__file__).with_name("native_rev10_action_hit.cpp")),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    result = subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    )
    assert (
        result.stdout.strip() == "complete actions preserve ports and skip descendants"
    )


def test_macro_receivers_share_source_probe(tmp_path: Path) -> None:
    import shutil

    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    native = root / "src/number_compiler/kernels/native_reverse"
    executable = tmp_path / "rev10_dispatch"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-DNUMBER_COMPILER_REV10_DISPATCH_TEST",
            "-DNUMBER_COMPILER_TEST_MACRO_REFUSAL",
            "-I",
            str(native),
            str(Path(__file__).with_name("native_rev10_dispatch.cpp")),
            str(native / "rev10.cpp"),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    result = subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    )
    assert result.stdout.strip() == "one source probe and exact packed fallback"


def test_lowered_cap_cartier_keeps_three_physical_fringe_ticks(tmp_path: Path) -> None:
    import hashlib
    import shutil

    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    root = Path(__file__).resolve().parents[3]
    native = root / "src/number_compiler/kernels/native_reverse"
    executable = tmp_path / "rev10_lowered_cap"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-DNUMBER_COMPILER_REV10_DISPATCH_TEST",
            "-DNUMBER_COMPILER_TEST_ACTION_CAP",
            "-I",
            str(native),
            str(Path(__file__).with_name("native_rev10_lowered_cap.cpp")),
            str(native / "rev10.cpp"),
            "-o",
            str(executable),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    result = subprocess.run(
        [str(executable)], check=True, capture_output=True, text=True, timeout=60
    )
    expected = {
        "2": (4611, "888568a2a928a119e3bd2d49fc3c07f4776bdba1a473c0a17d865503e6d4ef27"),
        "5": (4335, "b1f3c3921e51a0ea068a4a81576cacf3e840efc26281b8cd469232fea3d2225c"),
    }
    rows = dict(line.split(" ", 1) for line in result.stdout.splitlines())
    assert rows.keys() == expected.keys()
    for multiplier, digits in rows.items():
        width, digest = expected[multiplier]
        assert len(digits) == width
        assert hashlib.sha256(digits.encode("ascii")).hexdigest() == digest


def _literal_text(value: str, multiplier: int, ticks: int) -> str:
    for _ in range(ticks):
        digits: list[str] = []
        carry = 0
        for digit in value:
            product = multiplier * (ord(digit) - ord("0")) + carry
            digits.append(chr(ord("0") + product % 10))
            carry = product // 10
        while carry:
            digits.append(chr(ord("0") + carry % 10))
            carry //= 10
        value = "".join(reversed(digits)).lstrip("0") or "0"
    return value


@pytest.mark.parametrize(
    ("family", "multiplier", "motif"),
    (("2rev10", 2, "69207"), ("5rev10", 5, "96702")),
)
def test_installed_train_after_source_qualified_periodic_seam(
    family: str, multiplier: int, motif: str
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("requires installed native reverse wheel")
    suffix = "3141592653" * 90
    seed = (motif * 580 + suffix)[::-1]
    packet, work = _installed_cli(
        python, family, seed, 2048, dense=True, portable=False, front=True
    )
    assert packet["value"] == _literal_text(seed, multiplier, 2048)
    assert sum(row[3] for row in work) > 0
    assert sum(row[4] for row in work) > 0
    assert sum(row[5] for row in work) >= sum(row[3] for row in work)


@pytest.mark.parametrize(("dense", "updates"), ((False, 1), (True, -1)))
def test_forged_dense_work_receipt_is_rejected(
    dense: bool, updates: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.carry import native_reverse_actions
    from number_compiler.resources.ledger import ResourceLedger

    class Native:
        @staticmethod
        def multiply(
            source: str, multiplier: int, steps: int, side: int
        ) -> tuple[str, tuple[int, int, int, int, int, int, float, float]]:
            assert source == "73" and multiplier == 5 and steps == 128 and side == 3
            return "1", (0, 0, 0, updates, 0, 0, 0.0, 0.0)

    monkeypatch.setattr(native_reverse_actions, "_load", lambda: Native())
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", str(int(dense)))
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", raising=False)
    ledger = ResourceLedger()
    owner = ledger.register("dense receipt fixture", "scratch")
    try:
        with pytest.raises(RuntimeError, match="invalid native diagonal endpoint"):
            native_reverse_actions.diagonal_endpoint(
                ledger, owner, 73, 5, 128, 8192, lambda digits, _work: digits
            )
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("front_columns", "train_columns", "skipped", "lookups"),
    ((2, 3, 1, 3), (2, 1, -1, 3), (2, 1, 1, 1000)),
)
def test_forged_train_work_receipt_is_rejected(
    front_columns: int,
    train_columns: int,
    skipped: int,
    lookups: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.carry import native_reverse_actions
    from number_compiler.resources.ledger import ResourceLedger

    class Native:
        @staticmethod
        def multiply_front_profiled(
            source: str, multiplier: int, steps: int, side: int
        ) -> tuple[
            str,
            tuple[int, int, int, int, int, int, float, float],
            int,
            int,
            int,
            int,
            int,
        ]:
            assert source == "73" and multiplier == 5 and steps == 128 and side == 3
            return (
                "1",
                (0, 0, 0, 2, 0, 0, 0.0, 0.0),
                front_columns,
                1,
                train_columns,
                skipped,
                lookups,
            )

    monkeypatch.setattr(native_reverse_actions, "_load", lambda: Native())
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", "1")
    ledger = ResourceLedger()
    owner = ledger.register("train receipt fixture", "scratch")
    try:
        with pytest.raises(RuntimeError, match="invalid native"):
            native_reverse_actions.diagonal_endpoint(
                ledger, owner, 73, 5, 128, 8192, lambda digits, _work: digits
            )
    finally:
        ledger.mark_disposed(owner)
    assert ledger.nodes == ledger.entries == 0

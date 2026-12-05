"""Controls for the finite checked blank-start physical result."""

from __future__ import annotations

import json
from dataclasses import asdict
from pathlib import Path

import pytest

from devtools.checks.antihydra_physical_export import (
    EXPORT,
    verify_physical_native_export,
)
from number_compiler.sequences.antihydra import machine
from number_compiler.sequences.antihydra.physical_certificate import (
    PHYSICAL_RESULT_SHA256,
    decode_physical_contract,
    registered_physical_result,
    verify_physical_file,
)


def _contract() -> dict[str, object]:
    return {
        "version": 1,
        "family": "antihydra",
        "machine": "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA",
        "machine_sha256": "e3242f5f448ce2595028663052d10fa4ed742e048f2a991881dd866b2a44e330",
        "start": {"state": "A", "head": 0, "blank": True},
        "result": {
            "index": 3,
            "kind": "live-section",
            "value": 27,
            "ledger": 6,
            "separator": -7,
            "state": "E",
            "head": 17,
            "read": 0,
            "marked_intervals": [[-13, -8], [-6, 16]],
            "left": 201,
            "right": 218,
            "ticks": 419,
        },
        "proof": {
            "session": "Antihydra",
            "theorem": "Antihydra_Physical_Release.antihydra_blank_physical_three",
        },
    }


def _encode(packet: dict[str, object]) -> bytes:
    return (json.dumps(packet, separators=(",", ":")) + "\n").encode()


def test_finite_physical_result_and_bounded_file(tmp_path: Path) -> None:
    payload = _encode(_contract())
    path = tmp_path / "physical.json"
    path.write_bytes(payload)
    result = verify_physical_file(str(path), 3)
    assert asdict(result) == {
        "index": 3,
        "value": 27,
        "ledger": 6,
        "separator": -7,
        "state": "E",
        "head": 17,
        "read": 0,
        "marked_intervals": ((-13, -8), (-6, 16)),
        "left": 201,
        "right": 218,
        "ticks": 419,
        "machine": _contract()["machine"],
        "machine_sha256": _contract()["machine_sha256"],
        "certificate_sha256": PHYSICAL_RESULT_SHA256,
        "proof_session": "Antihydra",
        "proof_theorem": "Antihydra_Physical_Release.antihydra_blank_physical_three",
        "kind": "live-section",
    }
    with pytest.raises(ValueError, match="different index"):
        verify_physical_file(str(path), 4)
    assert registered_physical_result(2) is None
    path.write_bytes(payload + b" " * 4096)
    with pytest.raises(ValueError, match="certificate bytes"):
        verify_physical_file(str(path), 3)


@pytest.mark.parametrize(
    ("container", "field", "replacement"),
    (
        ("top", "machine", "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---1RA"),
        ("top", "machine_sha256", "0" * 64),
        ("start", "state", "B"),
        ("start", "blank", False),
        ("result", "index", 4),
        ("result", "value", 28),
        ("result", "ledger", 7),
        ("result", "separator", -6),
        ("result", "state", "F"),
        ("result", "head", 16),
        ("result", "read", 1),
        ("result", "marked_intervals", [[-13, -8], [-6, 17]]),
        ("result", "left", 200),
        ("result", "right", 219),
        ("result", "ticks", 418),
        ("proof", "session", "Foreign"),
        ("proof", "theorem", "Other.theorem"),
    ),
)
def test_mutated_contract_is_rejected(
    container: str, field: str, replacement: object
) -> None:
    packet = _contract()
    record = packet if container == "top" else packet[container]
    assert isinstance(record, dict)
    record[field] = replacement
    with pytest.raises(ValueError, match="registered export"):
        decode_physical_contract(_encode(packet))


def test_runtime_machine_table_and_code_are_both_bound(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    payload = _encode(_contract())
    monkeypatch.setattr(machine, "MACHINE", machine.MACHINE.replace("1RB", "1LB", 1))
    with pytest.raises(ValueError, match="runtime machine differs"):
        decode_physical_contract(payload)
    monkeypatch.undo()
    altered = list(machine.TRANSITIONS)
    altered[-1] = ((0, 1, 0), altered[-1][1])
    monkeypatch.setattr(machine, "TRANSITIONS", tuple(altered))
    with pytest.raises(ValueError, match="runtime machine differs"):
        decode_physical_contract(payload)


def test_registered_physical_certificate_decodes_without_literal_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def no_step(_machine: machine.LiteralMachine) -> None:
        raise AssertionError("certificate verification advanced the literal machine")

    monkeypatch.setattr(machine.LiteralMachine, "step", no_step)
    result = registered_physical_result(3)
    assert result is not None
    assert (result.value, result.head, result.left, result.right, result.ticks) == (
        27,
        17,
        201,
        218,
        419,
    )


def test_export_requires_one_exact_native_payload(tmp_path: Path) -> None:
    root = tmp_path / "export"
    root.mkdir()
    native = root / EXPORT
    package = tmp_path / "packaged.json"
    native.write_bytes(_encode(_contract()))
    package.write_bytes(native.read_bytes())
    assert verify_physical_native_export(root, package) == PHYSICAL_RESULT_SHA256
    package.write_bytes(package.read_bytes().replace(b'"head":17', b'"head":18'))
    with pytest.raises(ValueError, match="differs"):
        verify_physical_native_export(root, package)


@pytest.mark.parametrize(
    ("state", "read", "instruction"),
    (
        (0, 0, (1, 1, 1)),
        (0, 1, (1, 1, 0)),
        (1, 0, (0, -1, 2)),
        (1, 1, (1, -1, 4)),
        (2, 0, (1, -1, 3)),
        (2, 1, (1, -1, 2)),
        (3, 0, (1, -1, 0)),
        (3, 1, (0, -1, 1)),
        (4, 0, (1, -1, 5)),
        (4, 1, (1, 1, 4)),
        (5, 0, None),
        (5, 1, (0, 1, 0)),
    ),
)
def test_each_runtime_instruction_matches_the_checked_table(
    state: int, read: int, instruction: tuple[int, int, int] | None
) -> None:
    tape: set[int] = {-4, 7} | ({0} if read else set())
    subject = machine.LiteralMachine(state=state, ones=tape.copy())
    event = subject.step()
    if instruction is None:
        assert event is None and subject.halted
        assert (subject.state, subject.head, subject.ones, subject.time) == (
            state,
            0,
            tape,
            0,
        )
        return
    written, direction, target = instruction
    expected_tape = tape | {0} if written else tape - {0}
    assert event is not None and event.port == 2 * state + read
    assert (subject.state, subject.head, subject.ones, subject.time) == (
        target,
        direction,
        expected_tape,
        1,
    )

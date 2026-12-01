"""Verify the kernel-exported finite Antihydra physical result."""

from __future__ import annotations

import json
from dataclasses import dataclass
from hashlib import sha256
from importlib.resources import files
from pathlib import Path

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.sequences.antihydra import machine as literal_machine

PHYSICAL_RESULT_INDEX = 3
PHYSICAL_RESULT_ASSET = "kernels/antihydra_physical_v1.json"
PHYSICAL_RESULT_SESSION = "Antihydra"
PHYSICAL_RESULT_THEOREM = "Antihydra_Physical_Release.antihydra_blank_physical_three"
PHYSICAL_RESULT_SHA256 = (
    "f317034e0fa73a59d51d3636879107af701ef19f80ca9daa9f1e8cb0a3995345"
)
_MACHINE_ENCODING = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"
_MACHINE_DIGEST = "e3242f5f448ce2595028663052d10fa4ed742e048f2a991881dd866b2a44e330"
_MAX_CERTIFICATE_BYTES = 4096


@dataclass(frozen=True, slots=True)
class PhysicalResult:
    """A single finite blank-start execution certified by the named theorem."""

    index: int
    value: int
    ledger: int
    separator: int
    state: str
    head: int
    read: int
    marked_intervals: tuple[tuple[int, int], ...]
    left: int
    right: int
    ticks: int
    machine: str
    machine_sha256: str
    certificate_sha256: str
    proof_session: str
    proof_theorem: str
    kind: str = "live-section"


def _runtime_encoding() -> str:
    """Encode the actual runtime transition table using the public convention."""
    table = literal_machine.TRANSITIONS
    if type(table) is not tuple or len(table) != 6:
        raise ValueError("Antihydra runtime transition table has an invalid shape")
    rows: list[str] = []
    for row in table:
        if type(row) is not tuple or len(row) != 2:
            raise ValueError("Antihydra runtime transition row has an invalid shape")
        encoded = []
        for action in row:
            if action is None:
                encoded.append("---")
                continue
            if (
                type(action) is not tuple
                or len(action) != 3
                or any(type(value) is not int for value in action)
            ):
                raise ValueError("Antihydra runtime transition is malformed")
            write, direction, state = action
            if write not in (0, 1) or direction not in (-1, 1) or not 0 <= state < 6:
                raise ValueError("Antihydra runtime transition is outside its alphabet")
            encoded.append(f"{write}{'L' if direction < 0 else 'R'}{chr(65 + state)}")
        rows.append("".join(encoded))
    return "_".join(rows)


def _check_runtime_machine() -> None:
    encoded = _runtime_encoding()
    digest = sha256(encoded.encode("ascii")).hexdigest()
    if (
        encoded != _MACHINE_ENCODING
        or literal_machine.MACHINE != encoded
        or literal_machine.MACHINE_SHA256 != digest
        or digest != _MACHINE_DIGEST
    ):
        raise ValueError("Antihydra runtime machine differs from the checked encoding")
    start = literal_machine.LiteralMachine()
    if (
        start.state != 0
        or start.initial_head != 0
        or start.head != 0
        or start.left != 0
        or start.right != 0
        or start.ones
        or start.halted
    ):
        raise ValueError("Antihydra runtime machine has a different blank start")


def decode_physical_contract(payload: bytes) -> PhysicalResult:
    """Authenticate one exact Isabelle export and return its finite result."""
    if type(payload) is not bytes or len(payload) > _MAX_CERTIFICATE_BYTES:
        raise ValueError("invalid Antihydra physical certificate bytes")
    if sha256(payload).hexdigest() != PHYSICAL_RESULT_SHA256:
        raise ValueError("Antihydra physical certificate is not the registered export")
    try:
        packet = json.loads(payload)
    except (ValueError, UnicodeDecodeError) as error:
        raise ValueError("Antihydra physical certificate is malformed") from error
    expected = {
        "version": 1,
        "family": "antihydra",
        "machine": _MACHINE_ENCODING,
        "machine_sha256": _MACHINE_DIGEST,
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
            "session": PHYSICAL_RESULT_SESSION,
            "theorem": PHYSICAL_RESULT_THEOREM,
        },
    }
    if type(packet) is not dict or packet != expected:
        raise ValueError("Antihydra physical certificate contract differs")
    _check_runtime_machine()
    return PhysicalResult(
        index=3,
        value=27,
        ledger=6,
        separator=-7,
        state="E",
        head=17,
        read=0,
        marked_intervals=((-13, -8), (-6, 16)),
        left=201,
        right=218,
        ticks=419,
        machine=_MACHINE_ENCODING,
        machine_sha256=_MACHINE_DIGEST,
        certificate_sha256=PHYSICAL_RESULT_SHA256,
        proof_session=PHYSICAL_RESULT_SESSION,
        proof_theorem=PHYSICAL_RESULT_THEOREM,
    )


def verify_physical_file(path: str, index: int) -> PhysicalResult:
    """Verify a bounded local certificate for the requested physical index."""
    index = require_integer(index, "physical return index", 0)
    if type(path) is not str or not path:
        raise ValueError("physical certificate path must be nonempty")
    with Path(path).open("rb") as stream:
        payload = stream.read(_MAX_CERTIFICATE_BYTES + 1)
    result = decode_physical_contract(payload)
    if result.index != index:
        raise ValueError("Antihydra physical certificate has a different index")
    return result


def registered_physical_result(index: int) -> PhysicalResult | None:
    """Load the checked finite result when the requested index matches."""
    index = require_integer(index, "physical return index", 0)
    if index != PHYSICAL_RESULT_INDEX:
        return None
    resource = files("number_compiler").joinpath(PHYSICAL_RESULT_ASSET)
    with resource.open("rb") as stream:
        payload = stream.read(_MAX_CERTIFICATE_BYTES + 1)
    return decode_physical_contract(payload)

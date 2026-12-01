"""Verify the installed finite physical certificate with a literal oracle."""

from __future__ import annotations

import json
import tempfile
from dataclasses import asdict
from importlib.resources import files
from pathlib import Path

from number_compiler.sequences.antihydra.physical_certificate import (
    PHYSICAL_RESULT_ASSET,
    registered_physical_result,
    verify_physical_file,
)

# Independent physical step controls are kept in the test fixture, outside the wheel.
TABLE = (
    ((1, 1, 1), (1, 1, 0)),
    ((0, -1, 2), (1, -1, 4)),
    ((1, -1, 3), (1, -1, 2)),
    ((1, -1, 0), (0, -1, 1)),
    ((1, -1, 5), (1, 1, 4)),
    (None, (0, 1, 0)),
)


def main() -> None:
    result = registered_physical_result(3)
    assert result is not None
    assert registered_physical_result(4) is None
    state = head = left = right = 0
    tape: set[int] = set()
    for _ in range(result.ticks):
        instruction = TABLE[state][int(head in tape)]
        assert instruction is not None
        write, move, state = instruction
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += move
        left += move == -1
        right += move == 1
    assert (state, head, int(head in tape), left, right) == (
        4,
        result.head,
        result.read,
        result.left,
        result.right,
    )
    expected = {
        i for start, end in result.marked_intervals for i in range(start, end + 1)
    }
    assert tape == expected
    assert result.value == 27 and result.ledger == 6 and result.separator == -7
    payload = files("number_compiler").joinpath(PHYSICAL_RESULT_ASSET).read_bytes()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "physical.json"
        path.write_bytes(payload)
        assert verify_physical_file(str(path), 3) == result
        mutations = (
            (b"1RB", b"1LB"),
            (result.machine_sha256.encode("ascii"), b"0" * 64),
            (b'"index":3', b'"index":4'),
            (b'"value":27', b'"value":28'),
            (b'"head":17', b'"head":18'),
            (b'"left":201', b'"left":202'),
            (b'"ticks":419', b'"ticks":418'),
            (b'"Antihydra_Physical_Release', b'"Foreign_Physical_Release'),
        )
        for old, new in mutations:
            assert old in payload
            path.write_bytes(payload.replace(old, new, 1))
            try:
                verify_physical_file(str(path), 3)
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted altered physical field {old!r}")
        path.write_bytes(payload)
        try:
            verify_physical_file(str(path), 4)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted certificate at a different index")
    print(json.dumps(asdict(result)))


if __name__ == "__main__":
    main()

"""Work and exact digit assertions shared by installed octal CLI tests."""

import json
from typing import cast


def assert_xor_band_work(stdout: str, expected: str) -> dict[str, int]:
    packet = json.loads(stdout)
    info = packet["info"]
    assert info["spatial.digit-band"]["digits"] == expected
    counters = cast(
        "list[tuple[str, int]]",
        info["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"],
    )
    return dict(counters)

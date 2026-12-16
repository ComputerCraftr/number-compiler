"""Exercise the inverse table through the installed moving-cut command."""

import json
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.arithmetic.automata import mixed_radix_carry as carry


def verify() -> None:
    original = carry.compile_carry_support
    builds: list[int] = []

    def observed(max_work: int, *, inverse: bool = False) -> carry.CarrySupport:
        assert inverse
        packet = original(max_work, inverse=inverse)
        assert packet.work == 4093
        builds.append(packet.direct_steps)
        return packet

    name = "temporal.closed-form"
    with patch.object(carry, "compile_carry_support", observed):
        for tick, expected, steps in (
            (1901, 8980, [178]),
            (2001, 7635, [178, 0]),
            (2101, 3135, [178, 0]),
        ):
            output = StringIO()
            with redirect_stdout(output):
                assert (
                    main(
                        [
                            "5rev10",
                            "--seed",
                            "196",
                            "--nth",
                            str(tick),
                            "--no-value",
                            "--format",
                            "json",
                            "--info",
                            name,
                            "--temporal-closed-form-digits",
                            "4",
                        ]
                    )
                    == 0
                )
            packet = json.loads(output.getvalue())["info"][name]["views"]["endpoint"][
                "value"
            ]
            assert packet["physical_low_residue"] == expected
            assert packet["source_occurrences_materialized"] is False
            assert builds == steps


if __name__ == "__main__":
    verify()

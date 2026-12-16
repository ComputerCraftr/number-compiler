"""Independent physical and source-owner checks for packed first-birth actions."""

import os
import sys
from collections.abc import Callable
from pathlib import Path
from random import Random
from types import SimpleNamespace
from typing import cast
from unittest.mock import patch

import number_compiler
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_birth_action as birth,
)
from number_compiler.sequences.reverse_add.carry_boundary import (
    q19_one_birth_ingress as ingress,
)
from number_compiler.sequences.reverse_add.carry_boundary.border_carry_safety import (
    BorderTile,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def literal_action(pairs: bytes) -> bytes:
    result = bytearray()
    for carry in range(2):
        for prior in range(10):
            forward, previous = carry, prior
            lows: list[int] = []
            priors: list[int] = []
            for pair in pairs:
                lows.append((pair + forward) % 10)
                priors.append(previous)
                forward = (pair + forward) // 10
                previous = pair % 10
            mapping = 0
            for sheet in range(4):
                outer, inner = sheet & 1, sheet >> 1
                for index in range(len(pairs) - 1, -1, -1):
                    outer = (pairs[index] + outer) // 10
                    inner = (lows[index] + (priors[index] + outer) % 10 + inner) // 10
                mapping |= (outer + 2 * inner) << (2 * sheet)
            result.extend((10 * forward + previous, mapping))
    return bytes(result)


def source_pairs() -> list[int]:
    random = Random(42)
    atoms = [birth.atom(i) for i in range(19)]
    action = atoms[18]
    pairs = [17, 9, 18]
    for _ in range(8199):
        options = [(i, birth.compose(action, atoms[i])) for i in (0, 9, 18)]
        digit, action = random.choice(
            [(i, trial) for i, trial in options if birth.support(trial, 19) == 3]
        )
        pairs.append(digit)
    pairs.append(
        next(
            i
            for i in range(19)
            if birth.support(birth.compose(action, atoms[i]), 19) in (1, 2)
        )
    )
    pairs.extend(random.randrange(19) for _ in range(8000))
    pairs.append(5)
    return pairs


def main() -> None:
    assert (
        Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    )
    module = reflected_multiply_module()
    assert module is not None
    random = Random(921)
    for size in range(1, 65):
        for _ in range(8):
            block = bytes(random.randrange(19) for _ in range(size))
            assert module.q19_birth64_action(block) == literal_action(block)
    for payload in (b"", bytes((19,)), bytes(65)):
        try:
            module.q19_birth64_action(payload)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid native block accepted")
    pairs = source_pairs()
    digits = tuple(min(i, 9) for i in pairs) + tuple(
        i - min(i, 9) for i in reversed(pairs)
    )
    expected, inspected = ingress.first_birth_inner_carry(digits, 8302)
    assert (expected, inspected) == (0, 8203)
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        assert len(owner.arena.nodes) * 4 >= 8300
        calls: list[int] = []
        native_search = cast(
            "Callable[[bytes, bytes, int], tuple[bytes, int, int, int, int, int]]",
            module.q19_birth64_search,
        )

        def search(
            data: bytes, action: bytes, state: int
        ) -> tuple[bytes, int, int, int, int, int]:
            calls.append(len(data))
            return native_search(data, action, state)

        with (
            patch(
                "number_compiler.kernels.reflected_multiply_module",
                return_value=SimpleNamespace(q19_birth64_search=search),
            ),
            patch.object(
                birth,
                "read_initial_birth",
                side_effect=AssertionError("shared grammar opened"),
            ),
        ):
            assert ingress.bound_first_birth_inlet(
                owner,
                owner.initial,
                digits,
                BorderTile(2, 80, 99),
                2,
                8300,
                enabled=True,
            ) == (expected, inspected - 2)
        assert calls and max(calls) <= 1024
        assert ledger.counters[keys.REVERSE_Q19_BIRTH_NATIVE_CALLS] == len(calls)
        assert ledger.counters[keys.REVERSE_Q19_BIRTH_NATIVE_BLOCKS] > 1
        assert (
            ledger.counters[keys.REVERSE_Q19_BORDER_CONTROL_SOURCE_PAIR_INSPECTIONS]
            <= 8300
        )
        try:
            birth.read_initial_birth_native(owner, owner.initial, 10, 8300)
        except ValueError:
            pass
        else:
            raise AssertionError("changed source seam accepted")
        # The public border owner spends the first inspection on its
        # outer carry. Its ordinary budget leaves 8191 for the birth.
        before = ledger.counters[keys.REVERSE_Q19_BIRTH_NATIVE_CALLS]
        with patch.dict(
            os.environ, {"NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS": "1"}
        ):
            cert = owner.certify_border_growth(owner.initial, steps=2)
            cert.validate(owner, owner.initial)
            assert cert.growth_word == (1, 0)
            assert cert.source_pair_inspections == 8192
            assert ledger.counters[keys.REVERSE_Q19_BIRTH_NATIVE_CALLS] > before
        short = birth.read_initial_birth_native(owner, owner.initial, 9, 8200)
        assert short is not None and short.carry is None and short.inspected == 8200
        assert short.physical_reads == 8200
        exact = birth.read_initial_birth_native(owner, owner.initial, 9, 8201)
        assert exact is not None and (exact.carry, exact.inspected) == (0, 8201)
        assert exact.physical_reads == 8201
        baseline = ledger.nodes, ledger.entries
        ledger.tighten_limits(ledger.nodes + 4095, ledger.entries + 4)
        with patch(
            "number_compiler.kernels.reflected_multiply_module",
            return_value=SimpleNamespace(q19_birth64_search=search),
        ):
            calls.clear()
            fallback = birth.read_initial_birth_native(owner, owner.initial, 9, 8300)
            assert not calls and fallback is not None
            assert (fallback.carry, fallback.inspected) == (expected, inspected - 2)
            assert (ledger.nodes, ledger.entries) == baseline
    finally:
        owner.dispose()
    assert ledger.entries == ledger.nodes == 0


if __name__ == "__main__":
    main()

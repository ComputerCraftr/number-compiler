"""Bounded literal controls for the Antihydra section interface.

The independent table below describes individual physical steps. These tests
check finite examples and do not supply the unbounded spatial refinement.
"""

from __future__ import annotations

from dataclasses import dataclass, field

import pytest

from number_compiler.sequences.antihydra.blocks import kernel, terminal_effect
from number_compiler.sequences.antihydra.machine import LiteralMachine
from number_compiler.sequences.antihydra.runtime import run
from number_compiler.sequences.antihydra.support import STARTUP, section_suffix, sweep

# State A through F, read zero and one. A missing F/0 is the halt.
TABLE = (
    ((1, 1, 1), (1, 1, 0)),
    ((0, -1, 2), (1, -1, 4)),
    ((1, -1, 3), (1, -1, 2)),
    ((1, -1, 0), (0, -1, 1)),
    ((1, -1, 5), (1, 1, 4)),
    (None, (0, 1, 0)),
)


@dataclass
class LiteralOracle:
    state: int = 0
    head: int = 0
    tape: set[int] = field(default_factory=set[int])
    left: int = 0
    right: int = 0

    @property
    def port(self) -> int:
        return 2 * self.state + int(self.head in self.tape)

    def step(self) -> None:
        action = TABLE[self.state][int(self.head in self.tape)]
        assert action is not None
        write, move, target = action
        if write:
            self.tape.add(self.head)
        else:
            self.tape.discard(self.head)
        self.head += move
        self.left += int(move == -1)
        self.right += int(move == 1)
        self.state = target


def marked_section(separator: int, left: int, right: int) -> set[int]:
    return set(range(separator - left, separator)) | set(
        range(separator + 1, separator + right + 1)
    )


def is_section(oracle: LiteralOracle) -> bool:
    """Recognize a translated section from its two runs and right-hand head."""
    if oracle.state != 4 or not oracle.tape or oracle.head != max(oracle.tape) + 1:
        return False
    runs: list[list[int]] = []
    for position in sorted(oracle.tape):
        if runs and position == runs[-1][-1] + 1:
            runs[-1].append(position)
        else:
            runs.append([position])
    return (
        len(runs) <= 2
        and len(runs[-1]) >= 3
        and (len(runs) == 1 or runs[-1][0] - runs[0][-1] == 2)
    )


def assert_same_configuration(machine: LiteralMachine, oracle: LiteralOracle) -> None:
    assert (machine.state, machine.head, machine.ones, machine.left, machine.right) == (
        oracle.state,
        oracle.head,
        oracle.tape,
        oracle.left,
        oracle.right,
    )


def expand(word: tuple[tuple[int, int], ...]) -> list[int]:
    return [port for port, count in word for _ in range(count)]


def test_blank_startup_enters_empty_left_section_at_first_return() -> None:
    machine = LiteralMachine()
    oracle = LiteralOracle()
    expected_ports = [0, 2, 5, 4, 6, 0, 3, 9, 9, 9, 9]
    assert expand(STARTUP) == expected_ports
    target_tape = marked_section(-4, 0, 4)
    for tick, expected_port in enumerate(expected_ports):
        assert_same_configuration(machine, oracle)
        assert oracle.port == expected_port
        assert not is_section(oracle), f"early startup return at tick {tick}"
        event = machine.step()
        assert event is not None and event.port == expected_port
        oracle.step()
    assert_same_configuration(machine, oracle)
    assert (oracle.state, oracle.head, oracle.tape) == (4, 1, target_tape)
    startup = run(0)
    assert (machine.time, machine.head, machine.left, machine.right) == (
        startup.physical_ticks,
        startup.head,
        startup.left,
        startup.right,
    )
    assert machine.time == 11


@pytest.mark.parametrize("separator", (-5, 0, 9))
@pytest.mark.parametrize("a,b", ((0, 4), (2, 8), (1, 3), (3, 9)))
def test_section_first_return_preserves_tape_and_clocks(
    separator: int, a: int, b: int
) -> None:
    initial_head = separator + b + 1
    tape = marked_section(separator, a, b)
    machine = LiteralMachine(state=4, initial_head=initial_head, ones=tape.copy())
    oracle = LiteralOracle(state=4, head=initial_head, tape=tape.copy())
    next_a = a - 1 if b % 2 else a + 2
    next_b = 3 * (b // 2) + (3 if b % 2 else 2)
    next_separator = separator - 1
    next_head = next_separator + next_b + 1
    next_tape = marked_section(next_separator, next_a, next_b)
    h, balance, left, right = kernel((b + 4) % 2, 1).apply(b + 4, a)
    assert (h, balance) == (next_b + 4, next_a)
    expected_ports = [
        port for j in range(b // 2 - 1) for port in expand(sweep(j))
    ] + expand(section_suffix(a, b))
    assert len(expected_ports) == left + right
    for tick, expected_port in enumerate(expected_ports):
        assert_same_configuration(machine, oracle)
        assert oracle.port == expected_port
        assert tick == 0 or not is_section(oracle), f"early section at tick {tick}"
        event = machine.step()
        assert event is not None and event.port == expected_port
        oracle.step()
    assert_same_configuration(machine, oracle)
    assert (oracle.state, oracle.head, oracle.tape) == (4, next_head, next_tape)
    assert (oracle.left, oracle.right, oracle.head - initial_head) == (
        left,
        right,
        right - left,
    )


@pytest.mark.parametrize("separator", (-5, 0, 9))
@pytest.mark.parametrize("b", (3, 5, 11))
def test_odd_empty_ledger_first_halt_takes_no_step(separator: int, b: int) -> None:
    initial_head = separator + b + 1
    tape = marked_section(separator, 0, b)
    machine = LiteralMachine(state=4, initial_head=initial_head, ones=tape.copy())
    oracle = LiteralOracle(state=4, head=initial_head, tape=tape.copy())
    expected_ports = [
        port for j in range(b // 2 - 1) for port in expand(sweep(j))
    ] + expand(section_suffix(0, b))
    assert expected_ports[-1] == 10
    assert 10 not in expected_ports[:-1]
    left, right = terminal_effect(b + 4)
    assert len(expected_ports) - 1 == left + right
    for tick, expected_port in enumerate(expected_ports[:-1]):
        assert_same_configuration(machine, oracle)
        assert tick == 0 or not is_section(oracle), f"early section at tick {tick}"
        assert oracle.port == expected_port
        assert oracle.port != 10
        event = machine.step()
        assert event is not None and event.port == expected_port
        oracle.step()
    assert_same_configuration(machine, oracle)
    assert oracle.port == 10 and oracle.head == separator - 1
    k = b // 2
    assert oracle.tape == (
        {oracle.head + 1, oracle.head + 2}
        | set(range(oracle.head + 4, oracle.head + 4 + 3 * k))
    )
    assert (oracle.left, oracle.right) == (left, right)
    before = (
        machine.state,
        machine.head,
        machine.ones.copy(),
        machine.left,
        machine.right,
        machine.visited_min,
        machine.visited_max,
    )
    assert machine.step() is None and machine.halted
    assert machine.step() is None
    assert (
        machine.state,
        machine.head,
        machine.ones,
        machine.left,
        machine.right,
        machine.visited_min,
        machine.visited_max,
    ) == before

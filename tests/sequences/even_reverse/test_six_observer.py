"""Check the base-six observer against the physical step."""

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.sequences.even_reverse.core import step
from number_compiler.sequences.even_reverse.six_observer import candidate_word


def test_compressed_words_against_literal_steps() -> None:
    value = 1
    for tick in range(84):
        if tick >= 12:
            arena = SLPArena()
            digits = arena.materialize(candidate_word(arena, tick))
            result = 0
            for digit in digits:
                result = 6 * result + digit
            assert result == value
        value = step(value, 6, 3, max_bits=1024)


def test_large_observer_uses_repeat_nodes() -> None:
    arena = SLPArena()
    root = candidate_word(arena, 12 + 12 * 10**9)
    assert arena.nodes[root].length == 12_000_000_012
    assert len(arena.nodes) < 40


def test_repeated_six_blocks_stabilize_carry() -> None:
    from number_compiler.sequences.even_reverse.six_observer import SIX_PHASE_ROWS

    def carry(word: str, state: int) -> int:
        for digit in word:
            state = (3 * int(digit) + state) // 6
        return state

    for left, middle, right, _suffix in SIX_PHASE_ROWS:
        initial = carry("1", 0)
        left_state = carry(left, initial)
        assert carry(left, left_state) == left_state
        right_state = carry(middle, left_state)
        stable = carry(right, right_state)
        assert carry(right, stable) == stable

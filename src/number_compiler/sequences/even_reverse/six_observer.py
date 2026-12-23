"""Compressed observer for the twelve seed-one 3rev6 phases."""

from number_compiler.arithmetic.automata.slp import SLPArena
from number_compiler.arithmetic.contracts.input_validation import require_integer

# Each row is L, M, R, S for the phase word 1 L^j M R^j S.
SIX_PHASE_ROWS = (
    ("435120", "43510", "424131", "424133"),
    ("435120", "435120", "054501", "054503"),
    ("325230", "32523", "010545", "01054503"),
    ("325230", "325230", "314241", "31424133"),
    ("435120", "4351204", "314241", "31424133"),
    ("435120", "435120", "450105", "4501054503"),
    ("325230", "32523032", "501054", "501054503"),
    ("325230", "3252303", "241314", "24131424133"),
    ("435120", "4351204351", "131424", "131424133"),
    ("435120", "435120433", "545010", "54501054503"),
    ("325230", "32523032524", "450105", "4501054503"),
    ("325230", "32523032521", "241314", "24131424133"),
)


def candidate_word(arena: SLPArena, tick: int) -> int:
    """Build a proposed word with repeat nodes; this is not orbit authority."""
    require_integer(tick, "tick", 12)
    cycle, phase = divmod(tick - 12, 12)
    left, middle, right, suffix = SIX_PHASE_ROWS[phase]

    def word(text: str) -> int:
        return arena.word(tuple(int(digit) for digit in text))

    return arena.concat_many(
        (
            word("1"),
            arena.repeat(word(left), cycle),
            word(middle),
            arena.repeat(word(right), cycle),
            word(suffix),
        )
    )

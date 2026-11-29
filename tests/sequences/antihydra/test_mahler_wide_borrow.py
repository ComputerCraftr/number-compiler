"""An admitted wide Mahler source keeps both signed output lanes exact."""

from number_compiler.arithmetic.fields.two_adic import inverse_dyadic_parity_word
from number_compiler.sequences.antihydra.mahler_cyclic_prefix import (
    issued_cyclic_prefix,
)


def _literal_borrows(target: int, old: int, base: int, width: int) -> int:
    modulus = 1
    result = 0
    for index in range(width):
        modulus *= base
        result |= int(target % modulus < old % modulus) << index
    return result


def test_repeated_motif_signed_window_across_high_fibers() -> None:
    horizon = 4093
    motif = (1, 1, 0, 1, 1, 1, 1, 0)
    word = sum(motif[index % len(motif)] << index for index in range(horizon))
    inlet = inverse_dyadic_parity_word(word, horizon, gains=(3, 3), offsets=(0, -1))
    for high in (0, 1, 2, (1 << 143) + (1 << 99) + 15):
        source = inlet + (high << horizon) - 1
        physical = source + 1
        balance = horizon // 8
        first = None
        for tick in range(horizon):
            balance += 2 - 3 * (physical & 1)
            if balance < 0 and first is None:
                first = tick
            physical = 3 * physical >> 1
            if tick + 1 not in (2038, 2039, horizon):
                continue
            action = issued_cyclic_prefix(source, tick + 1)
            assert action is not None and action.extent == tick + 1
            current = physical - 1
            next_source = (3 * current + (current & 1)) // 2
            for bits, places in ((16, 4), (128, 16), (384, 70), (1024, 128)):
                window = action.source_window(source, bits=bits, decimal_places=places)
                window.verify_issued()
                assert window.next_binary == next_source % 2**bits
                assert window.next_decimal == next_source % 10**places
                assert window.binary_difference_borrows == _literal_borrows(
                    next_source, current, 2, bits
                )
                assert window.decimal_difference_borrows == _literal_borrows(
                    next_source, current, 10, places
                )
        assert first == 2038

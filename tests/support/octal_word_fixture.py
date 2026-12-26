"""Independent finite octal word oracle and observable test kernel."""

import pytest

from number_compiler.arithmetic.carry import octal_spatial_action


def octal_word_oracle(
    source: int, reflected: int, width: int, mode: int
) -> tuple[tuple[int, int, int], ...]:
    """Compute every inlet response with ordinary bounded integer arithmetic."""
    mask = (1 << (3 * width)) - 1
    rows: list[tuple[int, int, int]] = []
    for inlet in range(mode):
        product = mode * reflected + inlet
        digits = (source ^ product) & mask
        rows.append((digits, product >> (3 * width), (digits.bit_length() + 2) // 3))
    return tuple(rows)


def install_octal_word_spy(monkeypatch: pytest.MonkeyPatch) -> list[tuple[int, ...]]:
    """Install an exact observable oracle behind the existing kernel owner."""
    calls: list[tuple[int, ...]] = []

    def kernel(*args: int) -> tuple[tuple[int, int, int], ...]:
        calls.append(args)
        return octal_word_oracle(args[0], args[1], args[2], args[3])

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setattr(octal_spatial_action, "octal_word_kernel", lambda: kernel)
    monkeypatch.setattr(octal_spatial_action, "octal_selected_kernel", lambda: None)
    return calls

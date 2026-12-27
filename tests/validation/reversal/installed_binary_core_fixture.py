"""Check powered binary core publication in an installed wheel."""

import os
import sys

from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def main() -> None:
    if sys.argv[1] not in ("native", "pure"):
        raise ValueError("expected installed native or pure mode")
    # Recover the source polynomial from the independently iterated entry,
    # rather than embedding the seed's core or asking the phase owner for it.
    entry = 16
    for _ in range(540):
        entry += int(bin(entry)[2:][::-1], 2)
    bits = bin(entry)[2:]
    assert bits.startswith("101")
    after_prefix = bits[2:]
    leading = len(after_prefix) - len(after_prefix.lstrip("1"))
    trailing = len(bits) - len(bits.rstrip("0"))
    initial_k = min(leading, trailing)
    core = bits[2 + initial_k : len(bits) - initial_k]
    assert core and initial_k >= len(core) + 3
    assert bits == "10" + "1" * initial_k + core + "0" * initial_k
    horizon = 10**50
    turns, phase = divmod(horizon - 540, 4)
    assert phase == 0
    k = initial_k + turns
    modulus = 1_000_003
    scale = pow(2, initial_k, modulus) * pow(2, turns, modulus) % modulus
    core_value = int(core, 2)
    core_power = pow(2, len(core), modulus)
    # (3*2^L*t^2) + (M-2^L)*t for t=2^k, modulo modulus.
    expected_residue = (
        3 * core_power * scale * scale + (core_value - core_power) * scale
    ) % modulus
    flag_name = "NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH"
    for flag in (None, "0", "1"):
        if flag is None:
            os.environ.pop(flag_name, None)
        else:
            os.environ[flag_name] = flag
        term = ReverseAddPoweredTerm(16, horizon, base=2, max_context_nodes=10_000)
        try:
            width = term.width()
            assert width == 2 * k + len(core) + 2
            assert term.digit(0) == 0
            assert term.digit(width - 1) == 1
            assert term.digit(k) == int(core[-1])
            assert term.modular_residue(modulus) == expected_residue
            counters = term.resource_ledger.counters
            entry_rows = 182 if flag == "1" else 540
            assert counters["reverse_small_radix_binary_entry_rows"] == entry_rows
            assert counters["reverse_small_radix_physical_rows"] == entry_rows
            assert counters.get("reverse_small_radix_binary_sheath_attempts", 0) == (
                37 if flag == "1" else 0
            )
            assert counters["reverse_small_radix_binary_powered_publications"] == 1
            if flag != "1":
                assert (
                    "number_compiler.sequences.reverse_add.admission.binary_sheath_phase"
                    not in sys.modules
                )
        finally:
            workspace = term.source_workspace()
            workspace.dispose()
            assert workspace.ledger.nodes == workspace.ledger.entries == 0

        low = ReverseAddPoweredTerm(16, 1000, base=2, max_context_nodes=1000)
        try:
            assert low.width() == 532
            counters = low.resource_ledger.counters
            assert counters["reverse_small_radix_binary_entry_rows"] == 64
            assert not counters.get(
                "reverse_small_radix_binary_powered_publications", 0
            )
            assert not counters.get("reverse_small_radix_binary_sheath_attempts", 0)
        finally:
            workspace = low.source_workspace()
            workspace.dispose()
            assert workspace.ledger.nodes == workspace.ledger.entries == 0


if __name__ == "__main__":
    main()

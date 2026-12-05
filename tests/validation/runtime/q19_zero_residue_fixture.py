"""Check the installed zero-source dyadic receiver without a workspace."""

from __future__ import annotations

from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def main() -> None:
    term = ReverseAddPoweredTerm(0, 65536, shared_cache=False)
    assert term.modular_residue(2**18) == term.modular_residue(2**18) == 0
    assert term.published_workspace is None
    assert term.resource_ledger.counters["reverse_q19_dyadic_zero_source_reads"] == 2


if __name__ == "__main__":
    main()

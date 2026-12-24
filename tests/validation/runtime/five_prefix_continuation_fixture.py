"""Exercise the finite continuation through the installed family registry."""

from unittest.mock import patch

from number_compiler import FiveReverseTermQuery, NumberCompiler
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def main() -> None:
    compiler = NumberCompiler()
    query = FiveReverseTermQuery(4, seed=2580003, max_steps=4, max_state_bits=128)
    original = FiveReverseTerm._source_transfer_reserved
    with patch.object(
        FiveReverseTerm,
        "_source_transfer_reserved",
        autospec=True,
        side_effect=original,
    ) as transfer:
        result = compiler.project_reversal_phase(query, LucasPhaseDemand(4), "birth")
    assert transfer.call_count == 1
    assert transfer.call_args.args[1:3] == (2, True)
    assert isinstance(transfer.call_args.args[3], list)
    assert isinstance(result, SelectedWidth)
    assert result.residue_mod9 == 3
    assert result.physical_admission_steps == 2
    refused = compiler.project_reversal_phase(
        FiveReverseTermQuery(4, seed=25801, max_steps=4, max_state_bits=128),
        LucasPhaseDemand(4),
        "birth",
    )
    assert isinstance(refused, SelectedWidth)
    assert refused.residue_mod9 is None
    assert refused.physical_admission_steps == 2


if __name__ == "__main__":
    main()

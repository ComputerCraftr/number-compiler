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
    original = FiveReverseTerm.source_transfer_with_target
    for seed, horizon, residue in (
        (2580003, 4, 3),
        (2580003, 6, 3),
        (2580003, 7, 4),
        (45506097, 7, 4),
        (25801, 4, None),
    ):
        query = FiveReverseTermQuery(
            horizon, seed=seed, max_steps=horizon, max_state_bits=128
        )
        with patch.object(
            FiveReverseTerm,
            "source_transfer_with_target",
            autospec=True,
            side_effect=original,
        ) as transfer:
            result = compiler.project_reversal_phase(
                query, LucasPhaseDemand(horizon), "birth"
            )
        assert isinstance(result, SelectedWidth)
        assert result.residue_mod9 == residue
        assert result.physical_admission_steps == 2
        if residue is not None:
            assert transfer.call_count == 1
            assert transfer.call_args.args[0].seed == seed
        else:
            assert result.reason == "later selected width needs a closed source seam"


if __name__ == "__main__":
    main()

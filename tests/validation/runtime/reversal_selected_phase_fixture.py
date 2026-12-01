"""Detect physical expansion through the installed selected-phase API."""

from __future__ import annotations

import sys
from unittest.mock import patch

from number_compiler import (
    DoubleReverseTermQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.carry_boundary import q19_carry_window


def main() -> None:
    seed = int(sys.argv[1])
    compiler = NumberCompiler()
    with (
        patch.object(
            compiler, "project", side_effect=AssertionError("term projection")
        ) as endpoint,
        patch.object(
            FiveReverseTerm, "_next", side_effect=AssertionError("five row")
        ) as five_row,
        patch.object(
            ReverseSourceImageWorkspace,
            "_demanded_image",
            side_effect=AssertionError("Q19 image"),
        ) as q19_image,
        patch.object(
            q19_carry_window,
            "_native_segment",
            side_effect=AssertionError("Q19 native segment"),
        ) as native,
    ):
        for query, demand, expected in (
            (DoubleReverseTermQuery(4096, seed=196), LucasPhaseDemand(4096, 5, 16), 3),
            (FiveReverseTermQuery(2, seed=1000), LucasPhaseDemand(2), 1),
            (ReverseAddTermQuery(9, seed=seed), LucasPhaseDemand(9), 5),
        ):
            result = compiler.project_reversal_phase(query, demand, "birth")
            assert isinstance(result, SelectedWidth)
            assert result.residue_mod9 == expected
        for avoided in (endpoint, five_row, q19_image, native):
            assert avoided.call_count == 0


if __name__ == "__main__":
    main()

"""The residue-class chooser agrees with the literal geometry search."""

from itertools import product

from number_compiler.sequences.double_reverse.c0_pointed_aperture import (
    select_c0_aperture,
)


def test_first_viable_aperture_by_all_width_residues() -> None:
    for phase, ticks, stop in product(range(4), range(37), range(4, 27)):
        widths = [5]
        for t in range(ticks):
            widths.append(widths[-1] + ((phase + t) % 4 in (0, 3)))
        expected = None
        for anchor in range(ticks % 2, ticks + 1, 2):
            pairs = (ticks - anchor) // 2
            halo = stop + sum(
                (phase + anchor + 2 * i) % 4 in (1, 2) for i in range(pairs)
            )
            if halo <= widths[anchor]:
                expected = anchor, widths[anchor], halo
                break
        plan = select_c0_aperture(5, phase, ticks, stop)
        assert (
            None if plan is None else (plan.offset, plan.width, plan.halo)
        ) == expected

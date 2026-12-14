"""Independent physical controls for the bounded native C0 residual."""

from __future__ import annotations

from importlib import import_module
from types import ModuleType

import pytest

from tests.validation.reversal.test_reflected_boundary_closure import (
    literal_snapshots,
    low_digits,
)

pytestmark = pytest.mark.validation

_SHAPES = ((9967, 425, 417, 576), (8710, 434, 416, 1728))
_OFFSETS = (0, 2, 4, 42, 466)
_CELL_CAP = 8 * 1024 * 1024


@pytest.fixture(scope="module")
def physical_rows() -> dict[int, str]:
    ticks = {
        anchor + position
        for anchor, _, _, period in _SHAPES
        for offset in _OFFSETS
        for position in (offset, (offset - 2) % period)
    }
    return literal_snapshots(1, ticks)


def _module() -> ModuleType:
    native = import_module("number_compiler.kernels._reflected_multiply")
    assert hasattr(native, "suffix_residual")
    return native


def test_residual_matches_independent_physical_current_and_previous(
    physical_rows: dict[int, str],
) -> None:
    native = _module()
    for anchor, context, demand, period in _SHAPES:
        inlet = low_digits(physical_rows[anchor], context)
        quiet = int(inlet[0] < 5)
        for offset in _OFFSETS:
            current, previous, pairs, cells, refused, units, predecessor = (
                native.suffix_residual(
                    inlet,
                    demand,
                    period,
                    quiet,
                    offset,
                    _CELL_CAP,
                    0,
                    demand,
                    0,
                    demand,
                )
            )
            expected = low_digits(physical_rows[anchor + offset], demand)
            expected_previous = low_digits(
                physical_rows[anchor + (offset - 2) % period], demand
            )
            assert not refused
            assert current == expected and previous == expected_previous
            assert units == expected[0] and predecessor == expected_previous[0]
            stop = max(offset, (offset - 2) % period)
            assert pairs == stop // 2
            assert cells == pairs * (2 * context + 1 - quiet)
            # A narrow read keeps the exact output and its units guard while
            # avoiding a predecessor that is not demanded.
            narrow = native.suffix_residual(
                inlet,
                demand,
                period,
                quiet,
                offset,
                _CELL_CAP,
                413,
                demand - 413,
                0,
                0,
            )
            assert narrow[0] == expected[413:]
            assert narrow[1] == b"" and narrow[5] == expected[0]
            assert narrow[2] == offset // 2
            assert narrow[3] == narrow[2] * (2 * context + 1 - quiet)
            assert narrow[6] == (0 if offset == 0 else expected_previous[0])


def test_residual_rejects_foreign_geometry_and_preflights_work(
    physical_rows: dict[int, str],
) -> None:
    native = _module()
    inlet = low_digits(physical_rows[9967], 425)
    quiet = int(inlet[0] < 5)
    arguments = (inlet, 417, 576, quiet, 574)
    result = native.suffix_residual(*arguments, _CELL_CAP, 413, 3, 0, 0)
    assert not result[4] and result[3] > 0
    refused = native.suffix_residual(*arguments, result[3] - 1, 413, 3, 0, 0)
    assert refused == (b"", b"", 0, 0, True, 0, 0)
    assert native.suffix_residual(*arguments, result[3], 413, 3, 0, 0) == result
    immediate = native.suffix_residual(inlet, 417, 576, quiet, 0, 0, 413, 3, 0, 0)
    assert immediate[0] == inlet[413:416] and immediate[2:5] == (0, 0, False)
    assert immediate[5:] == (inlet[0], 0)
    for bad in (
        (inlet, 416, 576, quiet, 0, _CELL_CAP, 0, 1, 0, 0),
        (inlet, 417, 576, 1 - quiet, 0, _CELL_CAP, 0, 1, 0, 0),
        (inlet, 417, 576, quiet, 1, _CELL_CAP, 0, 1, 0, 0),
        (inlet, 417, 576, quiet, 576, _CELL_CAP, 0, 1, 0, 0),
        (inlet, 417, 576, quiet, 0, _CELL_CAP, 416, 2, 0, 0),
        (inlet[:50] + b"\x0a" + inlet[51:], 417, 576, quiet, 0, _CELL_CAP, 0, 1, 0, 0),
        (inlet, 417, 576, quiet, 0, -1, 0, 1, 0, 0),
    ):
        with pytest.raises(ValueError):
            native.suffix_residual(*bad)
    # The first admitted chart digit is valid, but its next paired action
    # violates the prescribed physical width phase and must refuse.
    phase_split = native.suffix_residual(
        bytes([1]) + bytes(424), 417, 576, 1, 2, _CELL_CAP, 0, 2, 0, 0
    )
    assert phase_split == (b"", b"", 1, 850, True, 0, 0)


def test_clipped_reflected_matches_both_physical_ports(
    physical_rows: dict[int, str],
) -> None:
    native = _module()
    inlet = low_digits(physical_rows[8710], 434)
    packed = bytes(
        inlet[index] | (inlet[index + 1] << 4) for index in range(0, len(inlet), 2)
    )
    for offset in _OFFSETS:
        previous_offset = (offset + 1726) % 1728
        required = (max(offset, previous_offset) // 2) * 869
        current = low_digits(physical_rows[8710 + offset], 416)
        previous = low_digits(physical_rows[8710 + previous_offset], 416)
        for start in (411, 412, 413):
            digits, prior, units, prior_units, cells, tiles, faces = (
                native.clipped_reflected(packed, offset, start, required)
            )
            assert digits == current[start:416]
            assert prior == previous[412:415]
            assert (units, prior_units) == (current[0], previous[0])
            assert cells == required and faces >= 4 * tiles
        # Extra retained bytes belong to the caller and are outside this inlet.
        assert native.clipped_reflected(packed + b"\xff" * 231, offset, 413, required)[
            :4
        ] == (current[413:416], previous[412:415], current[0], previous[0])


def test_clipped_reflected_rejects_bad_inlet_phase_cut_and_budget(
    physical_rows: dict[int, str],
) -> None:
    native = _module()
    inlet = low_digits(physical_rows[8710], 434)
    packed = bytes(
        inlet[index] | (inlet[index + 1] << 4) for index in range(0, len(inlet), 2)
    )
    required = 863 * 869
    with pytest.raises(TypeError):
        native.clipped_reflected(bytearray(packed), 0, 413, required)
    for arguments in (
        (packed[:-1], 0, 413, required),
        (packed + bytes(232), 0, 413, required),
        (packed, -1, 413, required),
        (packed, 1, 413, required),
        (packed, 1728, 413, required),
        (packed, 0, 410, required),
        (packed, 0, 414, required),
        (packed, 0, 413, -1),
        (packed, 0, 413, required - 1),
        (packed, 0, 413, _CELL_CAP + 1),
        (bytes((packed[0] & 0xF0,)) + packed[1:], 0, 413, required),
        (bytes(((packed[0] & 0xF0) | 5,)) + packed[1:], 0, 413, required),
        (packed[:50] + b"\xfa" + packed[51:], 0, 413, required),
    ):
        with pytest.raises(ValueError):
            native.clipped_reflected(*arguments)

"""The tracked finite witnesses reject tampering."""

import copy
import json

import pytest

from devtools.verification.check_2rev10_height import DATA, check, verify_witnesses


def test_height_witnesses_and_corruption() -> None:
    records = json.loads(DATA.read_text(encoding="utf-8"))
    for record in records:
        check(record)
        bad = copy.deepcopy(record)
        bad["S"] = str(-int(record["S"]) - 1)
        with pytest.raises(ValueError, match="bracket"):
            check(bad)
        bad = copy.deepcopy(record)
        bad["K"] = str(int(bad["K"]) + 1)
        with pytest.raises(ValueError, match="mask"):
            check(bad)
        bad = copy.deepcopy(record)
        bad["u"][0][0] = "0"
        bad["u"][0][1] = "0"
        bad["u"][0][2] = "0"
        with pytest.raises(ValueError, match="unimodular"):
            check(bad)


def test_rejects_invalid_types_duplicates_and_unimodular_bad_basis() -> None:
    from devtools.verification.check_2rev10_height import unique_object

    record = json.loads(DATA.read_text(encoding="utf-8"))[0]
    for key, value in (("N", True), ("cut", 332.0), ("S", 1.2), ("K", "00")):
        bad = copy.deepcopy(record)
        bad[key] = value
        with pytest.raises(ValueError):
            check(bad)
    bad = copy.deepcopy(record)
    bad["u"] = [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]
    with pytest.raises(ValueError, match="Gram"):
        check(bad)
    with pytest.raises(ValueError, match="duplicate"):
        json.loads('{"i":0,"i":1}', object_pairs_hook=unique_object)


def test_complete_witness_set_is_required() -> None:
    text = DATA.read_text(encoding="utf-8")
    verify_witnesses(text)
    records = json.loads(text)
    for altered in (records[:-1], records[::-1], records[:3] + records[:1], [None] * 4):
        with pytest.raises(ValueError, match="four ordered"):
            verify_witnesses(json.dumps(altered))


@pytest.mark.parametrize("bad_matrix", [None, [], [None] * 3, [[1, 2]] * 3])
def test_malformed_basis_shape_is_rejected(bad_matrix: object) -> None:
    record = json.loads(DATA.read_text(encoding="utf-8"))[0]
    record["u"] = bad_matrix
    with pytest.raises(ValueError, match="transform shape"):
        check(record)

"""The executable source table is development data, not physical authority."""

from hashlib import sha256

import pytest

from devtools.verification import rail_source_rows
from devtools.verification.rail_cycle_source_verify import SourceBoundary


def test_source_rows_bind_exact_cnf_and_keep_injective_order(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    a, b, c = bytes((1, 2)), bytes((1, 3)), bytes((8,))
    fixture = SourceBoundary(
        (frozenset((b, a)),),
        (frozenset((c, a, b)),),
        (frozenset((c,)),),
        bytes((4, 5)),
        bytes((4, 5)),
        384,
        3,
        768,
    )
    seen: list[tuple[int, int | None]] = []

    def reconstruct(seed: int, *, cut: int | None = None) -> SourceBoundary:
        seen.append((seed, cut))
        return fixture

    def encode(source: SourceBoundary) -> bytes:
        assert source is fixture
        return b"expected"

    monkeypatch.setattr(rail_source_rows, "reconstruct", reconstruct)
    monkeypatch.setattr(rail_source_rows, "_boundary_cnf", encode)
    result = rail_source_rows.source_rows(196, 151, b"expected")
    words = result["words"]
    rows = result["rows"]
    assert words == [[1, 2], [1, 3], [4, 5], [8]]
    assert rows == [[[0, 1], [0, 1, 3]], [[3], [0, 1, 3]], [[2], [2]]]
    assert result["cnf_sha256"] == sha256(b"expected").hexdigest()
    assert seen == [(196, 151)]
    with pytest.raises(ValueError, match="source CNF mismatch"):
        rail_source_rows.source_rows(196, 151, b"different")
    with pytest.raises(ValueError, match="unsupported"):
        rail_source_rows.source_rows(196, 999, b"expected")


def _literal(text: str, name: str) -> object:
    """Read one bounded HOL numeric-list literal without evaluating HOL or Python."""
    import json
    import re

    matches = re.findall(
        rf'definition {re.escape(name)} :: "[^"]+" where\s+"{re.escape(name)} = (\[.*?\])"',
        text,
        re.DOTALL,
    )
    if len(matches) != 1 or len(matches[0]) > 200_000:
        raise ValueError("missing, duplicate or oversized witness literal")
    try:
        return json.loads(matches[0])
    except (ValueError, RecursionError) as error:
        raise ValueError("invalid witness literal") from error


def _read_witness(
    text: str, seed: int, cut: int
) -> tuple[list[list[int]], list[list[list[int]]]]:
    import re
    from typing import cast

    name = f"rail_{seed}_{cut}_source"
    joined = re.findall(
        rf'definition {name}_rows :: "[^"]+" where\s+"{name}_rows = ([^"]+)"',
        text,
    )
    expected_join = (
        f"rail_shared_anchor_rows {name}_anchor {name}_entry "
        f"{name}_image ({name}_prefix_source, {name}_prefix_target)"
    )
    if len(joined) != 1 or " ".join(joined[0].split()) != expected_join:
        raise ValueError("invalid ordered row definition")
    values = [
        _literal(text, f"{name}_{part}")
        for part in (
            "words",
            "anchor",
            "entry",
            "image",
            "prefix_source",
            "prefix_target",
        )
    ]

    def items(value: object) -> list[object]:
        if type(value) is not list:
            raise ValueError("invalid witness list")
        return cast(list[object], value)

    def integers(value: object) -> list[int]:
        result: list[int] = []
        for item in items(value):
            if type(item) is not int or item < 0:
                raise ValueError("invalid witness integer")
            result.append(item)
        return result

    words, anchor, entry, image = (
        [integers(row) for row in items(group)] for group in values[:4]
    )
    prefix_source, prefix_target = map(integers, values[4:])
    if not anchor or len(entry) != len(anchor) or len(image) != len(anchor):
        raise ValueError("anchor length mismatch")
    if (
        not words
        or words != sorted(words)
        or len({tuple(w) for w in words}) != len(words)
    ):
        raise ValueError("invalid word order")
    if any(not w or any(d > 9 for d in w) for w in words):
        raise ValueError("invalid digit word")
    if any(
        not group or group != sorted(set(group)) or any(i >= len(words) for i in group)
        for group in (*anchor, *entry, *image, prefix_source, prefix_target)
    ):
        raise ValueError("invalid witness IDs")
    rows = [[x, y] for x, y in zip(entry, anchor, strict=True)]
    rows += [[x, y] for x, y in zip(image, anchor, strict=True)]
    rows.append([prefix_source, prefix_target])
    return words, rows


def _require_witness(
    text: str,
    seed: int,
    cut: int,
    words: list[list[int]],
    rows: list[list[list[int]]],
) -> None:
    if _read_witness(text, seed, cut) != (words, rows):
        raise ValueError("source witness mismatch")


def _check_four_digit_return(source: rail_source_rows.SourceRows) -> None:
    """Compare both executable laps with the complete five-digit relations."""
    from devtools.verification.rail_cycle_rup import source_fixture
    from devtools.verification.rail_joint_invariant import scan_fixture
    from devtools.verification.rail_overlap import compose_rail_cover_return

    fixture = source_fixture(source["seed"], source["cut"])
    scan = scan_fixture(fixture)
    if fixture.seed == 37:
        # The second lap splits here. Four-digit windows lose a correlation.
        with pytest.raises(ValueError, match="^split readout at step 1546$"):
            compose_rail_cover_return(fixture, scan, 4)
        return

    cover = compose_rail_cover_return(fixture, scan, 4)
    words = [bytes(word) for word in source["words"]]
    rows = source["rows"]
    n = len(cover.anchor) - 1
    assert len(rows) == 2 * n + 1
    assert [[words[k] for k in ids] for ids in rows[-1]] == [
        [cover.prefix_end],
        [cover.prefix_start],
    ]
    for buckets, relations, side in (
        (cover.entry, rows[:n], 0),
        (cover.anchor, rows[:n], 1),
        (cover.image, rows[n:-1], 0),
    ):
        for left, right, row in zip(buckets[:-1], buckets[1:], relations, strict=True):
            expected = {words[k] for k in row[side]}
            assert left == {w[:4] for w in expected}
            joined = {u + v[-1:] for u in left for v in right if u[1:] == v[:-1]}
            assert joined == expected
        assert buckets[-1] == {words[k][1:] for k in relations[-1][side]}


@pytest.mark.parametrize(
    ("seed", "cut"),
    [(12, 108), (37, 188), (97, 157), (97, 158), (196, 151), (196, 152)],
)
def test_source_data_matches_independent_source_and_pinned_cnf(
    seed: int, cut: int
) -> None:
    from pathlib import Path

    from devtools.verification.rail_rup_import import parse, verify_snapshot

    root = Path(__file__).resolve().parents[3]
    fixtures = Path(__file__).with_name("rail_rup_fixtures")
    stem = f"seed{seed}-cut{cut}-cover-return"
    cnf = (fixtures / f"{stem}.cnf").read_bytes()
    proof = (fixtures / f"{stem}.lrat").read_bytes()
    imported = parse(cnf, proof)
    assert verify_snapshot(cnf, proof) == (
        imported.variables,
        len(imported.clauses),
        len(imported.lines),
    )
    source = rail_source_rows.source_rows(seed, cut, cnf)
    theory = (
        root
        / "proofs/isabelle/shared/arithmetic"
        / f"rail_rup_{seed}_{cut}_source"
        / f"Rail_RUP_{seed}_{cut}_Source_Data.thy"
    )
    _require_witness(
        theory.read_text(encoding="ascii"), seed, cut, source["words"], source["rows"]
    )
    _check_four_digit_return(source)
    lines = cnf.splitlines(keepends=True)
    flipped = lines.copy()
    flipped[1] = b"1 0\n" if lines[1].startswith(b"-") else b"-1 0\n"
    with pytest.raises(ValueError, match="source CNF mismatch"):
        rail_source_rows.source_rows(seed, cut, b"".join(flipped))
    malformed = lines.copy()
    malformed[1] = b"2 0\n"
    with pytest.raises(ValueError, match="commitment"):
        parse(b"".join(malformed), proof)
    malformed[1] = b"1 2 0\n"
    with pytest.raises(ValueError, match="commitment"):
        parse(b"".join(malformed), proof)
    with pytest.raises(ValueError, match="clause count"):
        parse(b"".join(lines[:-1]), proof)


def test_literal_reader_rejects_malformed_and_duplicate_definitions() -> None:
    with pytest.raises(ValueError, match="missing, duplicate or oversized"):
        _literal("", "x")
    text = 'definition x :: "nat list" where "x = [1]"'
    with pytest.raises(ValueError, match="missing, duplicate or oversized"):
        _literal(text + text, "x")
    with pytest.raises(ValueError, match="invalid witness literal"):
        _literal('definition x :: "nat list" where "x = [1,]"', "x")


def test_witness_reader_rejects_changed_order_length_ids_and_prefix() -> None:
    from copy import deepcopy
    from pathlib import Path

    text = (
        Path(__file__).resolve().parents[3]
        / "proofs/isabelle/shared/arithmetic/rail_rup_196_151_source"
        / "Rail_RUP_196_151_Source_Data.thy"
    ).read_text(encoding="ascii")
    words, rows = _read_witness(text, 196, 151)
    name = "rail_196_151_source"
    half = len(rows) // 2
    anchor = [row[1] for row in rows[:half]]
    entry = [row[0] for row in rows[:half]]
    image = [row[0] for row in rows[half:-1]]
    prefix = rows[-1][0]
    prefix_target = rows[-1][1]

    def mutate(part: str, old: object, new: object) -> str:
        import json
        import re

        pattern = rf'({name}_{part} = )(\[.*?\])("\s*)'
        value = json.dumps(new, separators=(",", ":"))
        result, count = re.subn(
            pattern,
            lambda m: m.group(1) + value + m.group(3),
            text,
            count=1,
            flags=re.DOTALL,
        )
        assert count == 1 and _literal(text, f"{name}_{part}") == old
        return result

    for part, old, new in (
        ("entry", entry, entry[:-1]),
        ("image", image, image + [image[-1]]),
    ):
        with pytest.raises(ValueError, match="anchor length mismatch"):
            _read_witness(mutate(part, old, new), 196, 151)
    reordered = deepcopy(anchor)
    reordered[0], reordered[1] = reordered[1], reordered[0]
    changed_prefix = [0] if prefix != [0] else [1]
    changed_target = [0] if prefix_target != [0] else [1]
    changed_image = deepcopy(image)
    changed_image[0] = [0] if image[0] != [0] else [1]
    for changed in (
        mutate("anchor", anchor, reordered),
        mutate("prefix_source", prefix, changed_prefix),
        mutate("prefix_target", prefix_target, changed_target),
        mutate("image", image, changed_image),
    ):
        with pytest.raises(ValueError, match="source witness mismatch"):
            _require_witness(changed, 196, 151, words, rows)
    invalid = deepcopy(entry)
    invalid[0] = [len(words)]
    with pytest.raises(ValueError, match="invalid witness IDs"):
        _read_witness(mutate("entry", entry, invalid), 196, 151)

    for bad_ids in ([1, 0], [0, 0], [True], [-1]):
        invalid = deepcopy(entry)
        invalid[0] = list(bad_ids)
        with pytest.raises(ValueError, match="invalid witness"):
            _read_witness(mutate("entry", entry, invalid), 196, 151)

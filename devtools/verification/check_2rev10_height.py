"""Check finite relation-height witnesses using integer arithmetic.

For C_i = sum(c_{i,n} * 10**(-n-1)), the tested relation is
A + B*sqrt(2) + D*C_i = 0. This is finite evidence only.
"""

import json
from math import isqrt
from pathlib import Path
from typing import cast

DATA = Path(__file__).parent / "data" / "2rev10-height.json"


def determinant(m: list[list[int]]) -> int:
    a, b, c = m
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def canonical_integer(value: object) -> int:
    if type(value) is not str or len(value) > 1100:
        raise ValueError("expected bounded canonical integer string")
    digits = value.removeprefix("-")
    if not digits or not digits.isascii() or not digits.isdecimal():
        raise ValueError("expected canonical integer string")
    if (len(digits) > 1 and digits[0] == "0") or value == "-0":
        raise ValueError("expected canonical integer string")
    return int(value)


def unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def check(record: dict[str, object]) -> None:
    if set(record) != {"i", "N", "cut", "S", "K", "u"}:
        raise ValueError("unexpected certificate fields")
    i, n, exponent = record["i"], record["N"], record["cut"]
    if (
        type(i) is not int
        or i not in range(4)
        or type(n) is not int
        or n != 1000
        or type(exponent) is not int
        or exponent != 332
    ):
        raise ValueError("unexpected certificate parameters")
    f, h = 10**n, 10**exponent
    s = canonical_integer(record["S"])
    if s < 0 or not s * s < 2 * f * f < (s + 1) ** 2:
        raise ValueError("invalid square root bracket")
    scale = f // 10
    radicand = 2 * (scale << i) ** 2
    z = isqrt(radicand)
    if not z * z < radicand < (z + 1) ** 2:
        raise ValueError("invalid scaled root bracket")
    digits = str(z % scale).zfill(n - 1)
    k = int("".join("1" if d >= "5" else "0" for d in digits))
    if k != canonical_integer(record["K"]):
        raise ValueError("mask mismatch")
    raw = record["u"]
    if type(raw) is not list:
        raise ValueError("invalid transform shape")
    raw_rows = cast(list[object], raw)
    if len(raw_rows) != 3:
        raise ValueError("invalid transform shape")
    rows: list[list[object]] = []
    for row in raw_rows:
        if type(row) is not list:
            raise ValueError("invalid transform shape")
        values = cast(list[object], row)
        if len(values) != 3:
            raise ValueError("invalid transform shape")
        rows.append(values)
    u = [[canonical_integer(v) for v in row] for row in rows]
    if abs(determinant(u)) != 1:
        raise ValueError("transform is not unimodular")
    basis = [[a, b, d, a * f + b * s + d * k] for a, b, d in u[:2]]
    gram = [
        [sum(a * b for a, b in zip(v, w, strict=True)) for w in basis] for v in basis
    ]
    first = gram[0][0]
    second = first * gram[1][1] - gram[1][0] ** 2
    threshold = 7 * h * h
    if first < threshold or second < threshold * first:
        raise ValueError("Gram minor bound failed")
    # determinant_unit_floor and determinant_height_threshold use only the
    # unit determinant and F² to bound the full three-row Gram determinant.
    if second > 10**1335:
        raise ValueError("second Gram minor exceeds the proved ceiling")


def verify_witnesses(text: str) -> None:
    """Require the complete ordered set before checking any witness."""
    records: object = json.loads(text, object_pairs_hook=unique_object)
    if type(records) is not list:
        raise ValueError("expected four ordered certificates")
    raw_records = cast(list[object], records)
    if len(raw_records) != 4 or any(type(r) is not dict for r in raw_records):
        raise ValueError("expected four ordered certificates")
    typed = cast(list[dict[str, object]], raw_records)
    if [r.get("i") for r in typed] != list(range(4)):
        raise ValueError("expected four ordered certificates")
    for record in typed:
        check(record)


def main() -> None:
    verify_witnesses(DATA.read_text(encoding="utf-8"))
    print("Four exact height-10^332 certificates verified")


if __name__ == "__main__":
    main()

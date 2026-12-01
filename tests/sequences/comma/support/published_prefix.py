"""Independent, checksum-pinned published Comma prefix."""

from hashlib import sha256
from pathlib import Path


def published_rows() -> tuple[tuple[int, int], ...]:
    path = Path(__file__).parents[3] / "support" / "oeis" / "b367620.txt"
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == (
        "6b905a1bd72888bfef1bbea65d75c286a0a07e5652f3365a6bddd4a1f1011a5b"
    )
    return tuple(
        (int(index), int(value))
        for index, value in (row.split() for row in raw.decode("ascii").splitlines())
    )

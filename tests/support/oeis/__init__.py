"""Load checksum-pinned OEIS rows from local test data."""

from hashlib import sha256
from pathlib import Path


def oeis_rows(sequence: str) -> tuple[tuple[int, int], ...]:
    """Return the original OEIS indices alongside their values."""
    directory = Path(__file__).parent
    filename = f"b{sequence.removeprefix('A')}.txt"
    checksums = {
        name: digest
        for digest, name in (
            line.split()
            for line in (directory / "SHA256SUMS")
            .read_text(encoding="ascii")
            .splitlines()
        )
    }
    expected = checksums[filename]
    raw = (directory / filename).read_bytes()
    assert sha256(raw).hexdigest() == expected, f"{sequence} fixture checksum mismatch"
    return tuple(
        (int(index), int(value))
        for index, value in (line.split() for line in raw.decode("ascii").splitlines())
    )

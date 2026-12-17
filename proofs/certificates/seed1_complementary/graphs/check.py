"""Check seed-1 source strips and optionally rebuild the free-right graphs."""

from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile

from number_compiler.sequences.double_reverse.radix_window import _pair_digit

DIGESTS = {
    "seed1-unrestricted-complementary-forks.zip": "8e4428c9521af56f8f6fd83b79d2b87033e70955db4e744fb92a4fee714497c5",
    "seed1-complementary-absorption-and-one-bit-quotient.zip": "74532f892f3622ef7f31067e5e13aebe9f6fae7fe0daf2570320437b660311eb",
}


def carry(digit: int, inlet: int) -> int:
    return (2 * digit + int(inlet >= 5)) % 10


def main() -> None:
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("archive_directory", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for left in range(10):
        for middle in range(10):
            for right in range(10):
                assert _pair_digit(left, middle, right) == carry(
                    carry(middle, left), carry(right, middle)
                )
    with tempfile.TemporaryDirectory() as scratch:
        for name, digest in DIGESTS.items():
            archive = args.archive_directory / name
            if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
                raise ValueError(f"archive digest mismatch: {archive}")
            folder = Path(scratch) / name.removesuffix(".zip")
            folder.mkdir()
            with ZipFile(archive) as bundle:
                for item in bundle.infolist():
                    path = Path(item.filename)
                    if path.is_absolute() or ".." in path.parts:
                        raise ValueError("unsafe archive path")
                bundle.extractall(folder)
            subprocess.run(
                ["shasum", "-a", "256", "-c", "inputs.sha256"], cwd=folder, check=True
            )
            if "absorption" in name:
                result = subprocess.run(
                    ["python3", "motif_short.py"],
                    cwd=folder,
                    check=True,
                    capture_output=True,
                    text=True,
                )
                expected = (folder / "receipt-final.txt").read_text()
                assert result.stdout in expected
                print("source strips and absorption receipt agree", flush=True)
            if args.full:
                result = subprocess.run(
                    ["sh", "check.sh"],
                    cwd=folder,
                    env={**os.environ, "PYTHONOPTIMIZE": ""},
                    check=True,
                    capture_output=True,
                    text=True,
                )
                if "absorption" in name:
                    assert result.stdout == (folder / "receipt-final.txt").read_text()
                    for expected in (
                        "109 14 9 36 diag 0 toggle [7, 8, 9]",
                        "760 18 11 56 diag 0 toggle [9, 10, 13, 14]",
                        "5631 20 12 64 diag 0 toggle [12, 13, 14]",
                    ):
                        if expected not in result.stdout:
                            raise ValueError(f"missing selector receipt: {expected}")
                print(result.stdout, end="")
    print("production carry agrees on 1,000 neighborhoods", flush=True)


if __name__ == "__main__":
    main()

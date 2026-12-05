"""Filesystem revision of an already size-checked source-cycle export."""

from __future__ import annotations

from os import fstat
from stat import S_ISREG
from typing import IO

FileRevision = tuple[int, int, int, int, int]


def file_revision(reader: IO[bytes]) -> FileRevision | None:
    try:
        stamp = fstat(reader.fileno())
    except (OSError, AttributeError, ValueError):
        # Resources without a filesystem descriptor may still be read and
        # authenticated by digest. Their bytes do not cross store boundaries.
        return None
    if not S_ISREG(stamp.st_mode):
        return None
    return (
        stamp.st_dev,
        stamp.st_ino,
        stamp.st_size,
        stamp.st_mtime_ns,
        stamp.st_ctime_ns,
    )

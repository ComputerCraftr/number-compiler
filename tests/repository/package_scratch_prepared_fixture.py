"""Pause a scratch claim before its path is exposed to the package launcher."""

import os
import sys
import time
from pathlib import Path
from typing import Any, cast
from unittest.mock import patch

from devtools.checks import package_scratch as module
from tests.support.private_attributes import private_test_attribute

directory = sys.argv[1]
write = cast(Any, private_test_attribute(module, "_write"))


def pause_before_exposure(fd: int, record: dict[str, object]) -> None:
    if record["status"] == "active":
        os.close(fd)  # simulate loss of the lease while its owner still lives
        print(record["name"], flush=True)
        time.sleep(60)
    write(fd, record)


with (
    patch.object(module, "_registry", return_value=Path(directory)),
    patch.object(module, "_write", pause_before_exposure),
):
    module.claim_package_scratch(Path(directory))

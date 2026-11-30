"""Environment for testing a distribution independently of the checkout."""

from __future__ import annotations

import os
from collections.abc import Mapping


def installed_environment(source: Mapping[str, str] | None = None) -> dict[str, str]:
    """Copy the caller's environment without Python import-path overrides."""
    environment = dict(os.environ if source is None else source)
    for name in ("PYTHONPATH", "PYTHONHOME", "MYPYPATH"):
        environment.pop(name, None)
    return environment

"""Only signal failures of fully retired verifiers can be retried."""

import tempfile
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest

from devtools.checks import seal_supervisor
from devtools.checks.guard_output import GuardResult
from devtools.checks.pytest_shard_origin import OriginContext
from devtools.git_source import PreserveAcceptanceCheckoutError


@pytest.mark.parametrize(
    ("outcome", "status", "clean", "attempts"),
    (
        ("child_failed", -9, True, 2),
        ("child_failed", -15, True, 2),
        ("child_failed", 1, True, 1),
        ("timeout", -9, True, 1),
        ("child_failed", -9, False, 1),
    ),
)
def test_seal_retry_requires_retired_signal_failure(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    outcome: str,
    status: int,
    clean: bool,
    attempts: int,
) -> None:
    context = cast(
        OriginContext,
        SimpleNamespace(
            durable=True, durable_run=SimpleNamespace(closed=False), repository=tmp_path
        ),
    )
    limits: list[float] = []
    retries: list[int] = []

    def guard(*_args: object, timeout: float, **_kwargs: object) -> GuardResult:
        limits.append(timeout)
        return GuardResult(
            1, outcome, status, 0.01, None, 1, "test", 0.01, 1, 0, "", clean
        )

    def payload(_context: OriginContext) -> dict[str, object]:
        return {}

    monkeypatch.setattr(seal_supervisor, "context_payload", payload)
    monkeypatch.setattr(seal_supervisor, "run_guarded", guard)
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    with pytest.raises(RuntimeError if clean else PreserveAcceptanceCheckoutError):
        seal_supervisor.supervised_seal(context, timeout=5, on_retry=retries.append)
    assert len(limits) == attempts
    assert retries == ([status] if attempts == 2 else [])
    if attempts == 2:
        assert 0 < limits[1] < limits[0] <= 5
    assert bool(list(tmp_path.iterdir())) is not clean

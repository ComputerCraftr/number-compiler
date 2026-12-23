"""Preserve interrupted guard evidence before checkout retirement."""

from collections.abc import Mapping

from devtools.git_source import PreserveAcceptanceCheckoutError
from devtools.runs import EvidenceRun


def record_guard_interruption(
    run: EvidenceRun,
    name: str,
    source_before: Mapping[str, object],
    detail: str,
    *,
    acceptance: bool,
) -> None:
    """Record an escaped interrupt as unverified descendant cleanup."""
    try:
        run.record(
            {
                "name": name,
                "outcome": "measurement_failed",
                "process_outcome": "interrupted",
                "detail": f"guard cleanup unconfirmed after KeyboardInterrupt: {detail}",
                "cleanup_confirmed": False,
                "git_source_before": source_before,
                "git_source_after": None,
                "git_state_stable_for_mode": False if acceptance else None,
            }
        )
    except BaseException as error:
        if acceptance:
            raise PreserveAcceptanceCheckoutError(
                f"guard cleanup is unconfirmed and refusal evidence could not be "
                f"saved; preserving checkout at {run.root}"
            ) from error
        raise

"""Authenticate the scoped Entry theorem export against its source-cycle lease."""

from __future__ import annotations

import json
from hashlib import sha256
from importlib.resources import files
from typing import TYPE_CHECKING

from number_compiler.resources.metric_keys import comma as keys

if TYPE_CHECKING:
    from collections.abc import Callable

    from number_compiler.sequences.comma.source_cycle_store import _IndexedSourceCycle

SOURCE_ENTRY_ASSET = "kernels/comma_source_entry_v1.json"
SOURCE_ENTRY_EXPORT = "comma/source-entry-v1.json"
SOURCE_ENTRY_SESSION = "Comma_Source_Entry_Release"
SOURCE_ENTRY_THEOREM = "Comma_Source_Entry_Release.comma_source_entry_release_checked"
SOURCE_ENTRY_SHA256 = "e42e35c3dabb0cfa0b2309b392773451939d49734a1c3326ac9fed438818e369"
_SOURCE_ENTRY_MAX_BYTES = 4096
# Populated only after the exact native theorem export is accepted.
_REGISTERED_SOURCE_ENTRY_RECEIPTS: frozenset[str] = frozenset()


def verify_source_entry_receipt(payload: bytes, source_digest: str) -> None:
    """Require the exact native proof receipt and the active v4 source digest."""
    if type(payload) is not bytes or len(payload) > _SOURCE_ENTRY_MAX_BYTES:
        raise PermissionError("scoped Entry receipt exceeds its resource bound")
    if sha256(payload).hexdigest() != SOURCE_ENTRY_SHA256:
        raise PermissionError("scoped Entry receipt differs from the native export")
    try:
        packet: object = json.loads(payload)
    except (ValueError, UnicodeDecodeError) as error:
        raise PermissionError("scoped Entry receipt is malformed") from error
    expected = {
        "schema": "comma-source-entry-v1",
        "source_cycle_sha256": source_digest,
        "cycle_origin": ["N", 2, 10],
        "row": ["Z", 8, 1],
        "row_crossings": 9,
        "crossing": 4,
        "entry": ["Entry", 1, 0, 3],
        "exponent": 929,
        "cycle_decades": 924,
        "proof": {"session": SOURCE_ENTRY_SESSION, "theorem": SOURCE_ENTRY_THEOREM},
    }
    if type(packet) is not dict or packet != expected:
        raise PermissionError("scoped Entry receipt has a different source or theorem")


def issued_source_entry_receipt(
    source: _IndexedSourceCycle,
    *,
    charge_work: Callable[[int], None],
    charge_bits: Callable[[int], None],
) -> bool:
    """Verify a present export and keep absent receipt requests on the full fold."""
    source.require_active()
    charge_work(1)
    try:
        resource = files("number_compiler").joinpath(SOURCE_ENTRY_ASSET).open("rb")
    except FileNotFoundError:
        return False
    except OSError as error:
        raise PermissionError("cannot read the scoped Entry receipt") from error
    with resource as stream:
        charge_work(1)
        payload = stream.read(_SOURCE_ENTRY_MAX_BYTES + 1)
    source.ledger.bump(keys.COMMA_SOURCE_ENTRY_RECEIPT_READ_BYTES, len(payload))
    charge_bits(8 * len(payload))
    verify_source_entry_receipt(payload, source.artifact_sha256)
    source.require_active()
    if type(_REGISTERED_SOURCE_ENTRY_RECEIPTS) is not frozenset or not (
        _REGISTERED_SOURCE_ENTRY_RECEIPTS <= {SOURCE_ENTRY_SHA256}
    ):
        raise PermissionError("scoped Entry receipt registry is invalid")
    if SOURCE_ENTRY_SHA256 not in _REGISTERED_SOURCE_ENTRY_RECEIPTS:
        return False
    source.ledger.bump(keys.COMMA_SOURCE_ENTRY_RECEIPT_ADMISSIONS)
    return True

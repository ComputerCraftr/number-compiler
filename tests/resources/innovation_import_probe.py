"""Check an unrelated audit in a fresh interpreter."""

import sys

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.payload_audit import audit_registered_payloads


def main() -> None:
    name = "number_compiler.arithmetic.fields.symbolic_innovation"
    assert name not in sys.modules
    audit_registered_payloads(ResourceLedger())
    assert name not in sys.modules


if __name__ == "__main__":
    main()

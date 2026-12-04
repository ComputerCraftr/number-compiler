"""Exact physical two-cycle for a canonical octal source and its zero extension."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.radix import reverse_radix_integer
from number_compiler.resources.ledger import ResourceLedger

_SOURCE_DIGITS = "xor_rev8_periodic_source_digits"
_ADMISSIONS = "xor_rev8_periodic_admissions"
_BAND_DIGITS = "xor_rev8_periodic_band_digits"
_ENDPOINTS = "xor_rev8_periodic_endpoints"


@dataclass(frozen=True, slots=True)
class PeriodicWidthSource:
    """An authenticated nonzero source and its one-zero physical extension."""

    seed: int
    parent: int
    seed_extended: bool

    def binding(self) -> tuple[object, ...]:
        return self.seed, self.parent, self.seed_extended

    @property
    def retained_nodes(self) -> int:
        # The parent is derived from the already-owned seed, but may require a
        # second integer allocation when the source starts in the wider frame.
        return 4 + ((self.parent.bit_length() + 63) // 64 if self.seed_extended else 0)

    def _extended(self, index: int) -> bool:
        index = require_integer(index, "periodic source index", 0)
        return self.seed_extended != bool(index & 1)

    def bit_length(self, index: int) -> int:
        return self.parent.bit_length() + 3 * self._extended(index)

    def band(
        self, index: int, start: int, count: int, ledger: ResourceLedger
    ) -> tuple[int, ...]:
        extended = self._extended(index)
        start = require_integer(start, "octal digit coordinate", 0)
        count = require_integer(count, "octal band width", 1, 4096)
        if type(ledger) is not ResourceLedger:
            raise TypeError("periodic band needs its source work ledger")
        ledger.bump(_BAND_DIGITS, count)
        value = self.parent
        if extended:
            if start == 0:
                digits = [0]
                count -= 1
            else:
                start -= 1
                digits = []
        else:
            digits = []
        width = (self.parent.bit_length() + 2) // 3
        value = value >> (3 * start) if start < width else 0
        for _ in range(count):
            value, digit = divmod(value, 8)
            digits.append(digit)
        return tuple(digits)

    def value(self, index: int, ledger: ResourceLedger) -> int:
        if type(ledger) is not ResourceLedger:
            raise TypeError("periodic endpoint needs its source work ledger")
        ledger.bump(_ENDPOINTS)
        return self.parent << (3 * self._extended(index))


def issue_periodic_width(
    seed: int, ledger: ResourceLedger
) -> PeriodicWidthSource | None:
    """Admit only a checked two-cycle from either of its physical widths."""
    seed = require_integer(seed, "periodic source seed", 0)
    if type(ledger) is not ResourceLedger:
        raise TypeError("periodic source requires its work ledger")
    if not seed:
        return None
    seed_extended = seed % 8 == 0
    parent = seed >> 3 if seed_extended else seed
    if parent % 8 == 0:
        return None
    width = (parent.bit_length() + 2) // 3
    leading = parent >> (3 * (width - 1))
    if (3 * leading) % 8 != parent % 8:
        return None
    reflected = reverse_radix_integer(parent, 8)
    ledger.bump(_SOURCE_DIGITS, width)
    if 3 * reflected != parent ^ (parent << 3):
        return None
    ledger.bump(_ADMISSIONS)
    return PeriodicWidthSource(seed, parent, seed_extended)

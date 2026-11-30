"""Typed output channels for the source-protected temporal bank."""

from enum import Enum
from typing import TypeAlias

from number_compiler.arithmetic.fields.decimal_pair_partition import (
    DECIMAL_PAIR_BANDS,
    DecimalPairBand,
)


class TemporalBankChannel(Enum):
    """Typed identities for non-band outputs of the double-reverse bank."""

    F5 = "f5"
    CARRY_LEFT = "carry_left"
    CARRY_RIGHT = "carry_right"
    CARRY_XOR = "carry_xor"
    BORROW_LEFT_0 = "borrow_left_0"
    BORROW_LEFT_1 = "borrow_left_1"
    BORROW_RIGHT_0 = "borrow_right_0"
    BORROW_RIGHT_1 = "borrow_right_1"
    GROWTH_LEFT = "growth_left"
    GROWTH_RIGHT = "growth_right"


BankChannel: TypeAlias = DecimalPairBand | TemporalBankChannel
BANK_CHANNELS: tuple[BankChannel, ...] = (
    *DECIMAL_PAIR_BANDS,
    *tuple(TemporalBankChannel),
)


def bank_channel_name(channel: BankChannel) -> str:
    """Return the established serialized spelling for a typed bank channel."""
    value: object = channel.value
    if type(value) is not str:
        raise TypeError("bank channel identity has no string wire spelling")
    return value


def parse_bank_channel(value: object) -> BankChannel:
    """Parse a wire spelling once at a public observation boundary."""
    if isinstance(value, (DecimalPairBand, TemporalBankChannel)):
        return value
    if type(value) is not str:
        raise ValueError("unknown temporal bank output channel")
    try:
        return DecimalPairBand(value)
    except ValueError:
        try:
            return TemporalBankChannel(value)
        except ValueError as exc:
            raise ValueError("unknown temporal bank output channel") from exc

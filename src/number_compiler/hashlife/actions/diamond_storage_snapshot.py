"""Read-only storage identities for canonical diamond arena audits."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from number_compiler.hashlife.interfaces.diamond_kernel import (
        FiniteExpression,
        PrimitiveKernel,
    )


@dataclass(frozen=True, slots=True)
class DiamondKernelStorageSnapshot:
    kernel_owner: int
    expression_owner: int
    kernel_store_identity: int
    expression_store_identity: int
    kernels: Sequence[PrimitiveKernel]
    expressions: Sequence[FiniteExpression]

"""Read-only payload validation for the shared primitive kernel arena."""

from number_compiler.arithmetic.carry.carry_monoid import CarryFn
from number_compiler.arithmetic.contracts.block_effect import BoundarySide
from number_compiler.arithmetic.contracts.block_kernel import (
    BaseBlockEffect,
    BaseLeftState,
    BaseRightState,
    FiniteBlockEffect,
)
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_in_range,
    is_exact_object_tuple,
)
from number_compiler.arithmetic.contracts.scoped_handles import (
    ActionProgramID,
    ArenaHandle,
    TransferSummaryID,
)
from number_compiler.arithmetic.radix_division import SymbolicBinaryDivisionEffect
from number_compiler.hashlife.interfaces.diamond_kernel import (
    DiamondKernelArena,
    FiniteExpression,
    KernelApplication,
    KernelTemplate,
    KernelTemplateKey,
    PrimitiveKernel,
)
from number_compiler.hashlife.observation.diamond_observers import NonblankBlockEffect
from number_compiler.projection.digit_terminal import (
    DigitLeftState,
    DigitNormalizeBlockEffect,
)
from number_compiler.resources.ledger import ResourceLedger


class PrimitiveKernelPayloadAudit:
    def __init__(self, ledger: ResourceLedger) -> None:
        self.ledger = ledger
        actual = dict(ledger.iter_containers())
        self.kernels = tuple(
            root
            for root in ledger.iter_execution_roots()
            if type(root) is DiamondKernelArena
            and root.ledger is ledger
            and root.storage_is_registered(actual)
        )
        self.domain_ids = {
            id(domain): kernel
            for arena in self.kernels
            for kernel in arena.audit_snapshot().kernels
            for domain in (kernel.left, kernel.right)
            if any(container is domain for container in actual.values())
        }
        self._kernel_checks: dict[int, bool] = {}

    def recognizes(self, value: object) -> bool:
        return (
            type(value)
            in (
                PrimitiveKernel,
                FiniteExpression,
                KernelApplication,
                KernelTemplateKey,
                KernelTemplate,
            )
            or isinstance(value, ArenaHandle)
            and value.kind.startswith("diamond-")
        )

    def valid_handle(self, value: object) -> bool:
        if not isinstance(value, ArenaHandle) or not is_exact_integer_in_range(
            value.local_id
        ):
            return False
        if type(value) is ActionProgramID and value.kind == "diamond-kernel":
            return any(
                value.owner is arena.owner
                and value.local_id < len(arena.audit_snapshot().kernels)
                for arena in self.kernels
            )
        if type(value) is TransferSummaryID:
            if value.kind == "diamond-finite-expression":
                return any(
                    value.owner is arena.owner
                    and value.local_id < len(arena.audit_snapshot().expressions)
                    for arena in self.kernels
                )
            if value.kind == "finite-port-function":
                return any(
                    value.owner is arena.functions.owner
                    and value.local_id < arena.functions.node_count
                    for arena in self.kernels
                )
        return False

    def domain(self, value: object) -> bool:
        """Only the actual original primitive domain tuple is a semantic root."""
        kernel = self.domain_ids.get(id(value))
        return kernel is not None and self._kernel(kernel)

    def _kernel(self, value: PrimitiveKernel) -> bool:
        found = self._kernel_checks.get(id(value))
        if found is not None:
            return found
        valid = _kernel_fields(self, value)

        if valid and type(value.effect) is not SymbolicBinaryDivisionEffect:
            valid = value.left == value.effect.boundary_universe(
                BoundarySide.LEFT
            ) and value.right == value.effect.boundary_universe(BoundarySide.RIGHT)
        self._kernel_checks[id(value)] = valid
        return valid

    def valid(self, value: object) -> bool:
        if isinstance(value, ArenaHandle):
            return self.valid_handle(value)
        if type(value) is PrimitiveKernel:
            return self._kernel(value)
        if type(value) is FiniteExpression:
            return (
                is_exact_integer_in_range(value.domain, 1, (1 << 64) + 1)
                and type(value.bits) is tuple
                and len(value.bits) == (value.domain - 1).bit_length()
                and all(
                    type(bit) is TransferSummaryID
                    and bit.kind == "finite-port-function"
                    and self.valid_handle(bit)
                    for bit in value.bits
                )
                and len({bit.owner for bit in value.bits}) <= 1
            )
        if type(value) is KernelApplication:
            return (
                type(value.kernel) is ActionProgramID
                and value.kernel.kind == "diamond-kernel"
                and self.valid_handle(value.kernel)
                and value.operation in ("advance", "emit")
                and is_exact_integer_in_range(value.side, 0, 2)
                and type(value.arguments) is tuple
                and len(value.arguments) == (2 if value.operation == "advance" else 3)
                and all(
                    type(item) is TransferSummaryID
                    and item.kind == "diamond-finite-expression"
                    and item.owner is value.kernel.owner
                    and self.valid_handle(item)
                    for item in value.arguments
                )
            )
        if type(value) is KernelTemplateKey:
            if not (
                type(value.kernel) is ActionProgramID
                and value.kernel.kind == "diamond-kernel"
                and self.valid_handle(value.kernel)
                and value.operation in ("advance", "emit")
                and is_exact_integer_in_range(value.side, 0, 2)
                and type(value.constants) is tuple
            ):
                return False
            arena = next(
                arena for arena in self.kernels if arena.owner is value.kernel.owner
            )
            primitive = arena.audit_snapshot().kernels[value.kernel.local_id]
            domains = (
                (
                    len(primitive.left if value.side == 0 else primitive.right),
                    primitive.blank + 1,
                )
                if value.operation == "advance"
                else (primitive.left_count, primitive.blank + 1, primitive.right_count)
            )
            return len(value.constants) == len(domains) and all(
                item is None or is_exact_integer_in_range(item, 0, domain)
                for item, domain in zip(value.constants, domains, strict=True)
            )
        if type(value) is KernelTemplate:
            return (
                type(value.function) is TransferSummaryID
                and value.function.kind == "diamond-finite-expression"
                and self.valid_handle(value.function)
                and type(value.parameters) is tuple
                and len(value.parameters) in (2, 3)
                and all(
                    type(item) is TransferSummaryID
                    and item.kind == "diamond-finite-expression"
                    and item.owner is value.function.owner
                    and self.valid_handle(item)
                    for item in value.parameters
                )
            )
        return False


def _kernel_fields(self: PrimitiveKernelPayloadAudit, value: PrimitiveKernel) -> bool:
    if (
        value.ledger is not self.ledger
        or not is_exact_object_tuple(value.left)
        or not is_exact_object_tuple(value.right)
        or not value.left
        or not value.right
        or not any(
            any(item is value for item in arena.audit_snapshot().kernels)
            for arena in self.kernels
        )
    ):
        return False
    left_states = value.left
    right_states = value.right
    effect = value.effect
    if not is_exact_integer_in_range(effect.blank, 0, 1 << 64):
        return False
    if type(effect) is BaseBlockEffect:
        return all(
            type(state) is BaseLeftState
            and is_exact_integer_in_range(state.carry, 0, 2)
            and is_exact_integer_in_range(state.previous_pair, -1, effect.blank + 1)
            and type(state.blank_seen) is bool
            and type(state.sink) is bool
            for state in left_states
        ) and all(
            type(state) is BaseRightState
            and type(state.forward_suffix) is CarryFn
            and type(state.backward_suffix) is CarryFn
            for state in right_states
        )
    if type(effect) is DigitNormalizeBlockEffect:
        return all(
            type(state) is DigitLeftState
            and is_exact_integer_in_range(state.carry, 0, 2)
            and type(state.blank_seen) is bool
            and type(state.sink) is bool
            for state in left_states
        ) and all(type(state) is int and state == 0 for state in right_states)
    if type(effect) is FiniteBlockEffect:
        return (
            all(type(state) is int for state in (*left_states, *right_states))
            and left_states == tuple(range(effect.left_count))
            and right_states == tuple(range(effect.right_count))
        )
    if type(effect) is SymbolicBinaryDivisionEffect:
        effect.__post_init__()
        return (
            left_states == (0,)
            and right_states == (0,)
            and value.left_count == 1
            and value.right_count == 2 * effect.radix
        )
    if type(effect) is NonblankBlockEffect:
        return all(
            is_exact_integer_in_range(state, 0, 2)
            for state in (*left_states, *right_states)
        )
    kernel_arena = next(
        (
            arena
            for arena in self.kernels
            if any(candidate is value for candidate in arena.audit_snapshot().kernels)
        ),
        None,
    )
    hooks = value.family_hooks
    if kernel_arena is None or hooks is None or kernel_arena.family_hooks is not hooks:
        return False
    if not hooks.owns_effect(effect):
        return False
    state_bounds = getattr(effect, "diamond_boundary_state_bounds", None)
    if callable(state_bounds):
        try:
            bounds = state_bounds()
        except (TypeError, ValueError):
            return False
        if not is_exact_object_tuple(bounds) or len(bounds) != 2:
            return False
        lower, upper = bounds
        if type(lower) is not int or type(upper) is not int or lower > upper:
            return False
        return all(
            is_exact_integer_in_range(state, lower, upper)
            for state in (*left_states, *right_states)
        )
    boundary_universe = getattr(effect, "boundary_universe", None)
    if callable(boundary_universe):
        try:
            left = boundary_universe(BoundarySide.LEFT)
            right = boundary_universe(BoundarySide.RIGHT)
        except (TypeError, ValueError, OSError):
            return False
        return (
            is_exact_object_tuple(left)
            and is_exact_object_tuple(right)
            and left_states == left
            and right_states == right
        )
    return False

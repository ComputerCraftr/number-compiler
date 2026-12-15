"""Compile the joint binary--quinary carry relation, then project masks.

The local Newton contraction issues ten atomic *joint* receiving supports.
Mask admission is a finite zeta union of these supports. This commutes with
projection, whereas independently merging the two output ports does not
preserve their correlation. The public native ABI still consumes the two
marginal masks; the joint table is also available to composed factor owners.
"""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded

from .lucas_tensor import BooleanFactor, LucasTensorReadout, contract_lucas_coefficient

# Ten input cells, ten joint output cells, four bits per exact count.
_PRECISION = 400
CARRY_FACTOR_WORK_LIMIT = 60_000
CARRY_FACTOR_WORKSPACE_WORDS = 8192


@dataclass(frozen=True, slots=True)
class CarrySupport:
    table: bytes
    work: int
    evaluations: int
    separator: int
    joint: tuple[int, ...]


def compile_carry_support(max_work: int, *, inverse: bool = False) -> CarrySupport:
    """Issue joint supports once, then project the directed receiving ports.

    The four low residue values use two Boolean coordinates and the binary
    inlet uses one. Puncture the fifth residue into a separate coefficient
    problem. Each of the ten input cells receives exactly one joint output.
    Expand only the fixed local mask alphabet, never a temporal word.
    """
    if type(inverse) is not bool:
        raise TypeError("inverse carry chart must be Boolean")
    if type(max_work) is not int or max_work < 0:
        raise ValueError("invalid carry factor work budget")
    # Fixed factor construction, ten joint-count decodes of ten lanes,
    # and 93 mask unions and projections. No hidden per-mask tensor calls.
    # One Boolean-zeta union per nonempty residue subset on each binary
    # sheet. Joint support for both sheets is their union. The inverse
    # chart is the transpose of the same authenticated ten-cell relation.
    setup = 20 + 100 + 2 * 32 + 3 * 31 + 93 * 8 + (10 if inverse else 0)
    if max_work < setup:
        raise BlockContextBudgetExceeded("carry factor setup exceeds work budget")

    def response(r: int, h: int) -> int:
        q, s = divmod(2 * r + h, 5)
        return 1 << (4 * (5 * q + s))

    def contract(
        factors: tuple[BooleanFactor, ...], axes: tuple[int, ...], budget: int
    ) -> LucasTensorReadout:
        return contract_lucas_coefficient(
            factors + tuple(BooleanFactor((i,), (-1, 1)) for i in axes),
            axes,
            prime=2,
            precision=_PRECISION,
            max_work=budget,
            max_width=12,
        )

    low = contract(
        (
            BooleanFactor((0, 1), tuple(1 << (40 * r) for r in range(4))),
            BooleanFactor((2,), (1, 1 << 200)),
            BooleanFactor(
                (0, 1, 2), tuple(response(r, h) for h in (0, 1) for r in range(4))
            ),
        ),
        (0, 1, 2),
        max_work - setup,
    )
    high = contract(
        (
            BooleanFactor((), (1 << 160,)),
            BooleanFactor((0,), (1, 1 << 200)),
            BooleanFactor((0,), tuple(response(4, h) for h in (0, 1))),
        ),
        (0,),
        max_work - setup - low.work,
    )
    value = low.value + high.value
    if value.bit_length() > _PRECISION:
        raise ArithmeticError("carry support left its count coordinates")
    atoms: list[int] = []
    for index in range(10):
        counts = tuple((value >> (40 * index + 4 * j)) & 15 for j in range(10))
        if sum(counts) != 1:
            raise ArithmeticError("carry support has a nonunique extension")
        atoms.append(sum(1 << j for j in range(10) if counts[j]))
    if len(set(atoms)) != 10:
        raise ArithmeticError("carry action is not bijective")
    if inverse:
        transposed = [0] * 10
        for inlet, target in enumerate(atoms):
            transposed[target.bit_length() - 1] = 1 << inlet
        atoms = transposed
    sheets = [[0] * 32 for _ in range(2)]
    for h in range(2):
        for mask in range(1, 32):
            bit = mask & -mask
            sheets[h][mask] = (
                sheets[h][mask ^ bit] | atoms[5 * h + bit.bit_length() - 1]
            )
    table = bytearray(128)
    joint = [0] * 128
    for r_mask in range(1, 32):
        a, b = sheets[0][r_mask], sheets[1][r_mask]
        for h_mask, mask in enumerate((a, b, a | b), 1):
            if mask.bit_count() != r_mask.bit_count() * h_mask.bit_count():
                raise ArithmeticError("joint carry support lost an inlet")
            q = int(bool(mask & 31)) | (2 * int(bool(mask >> 5)))
            s = (mask & 31) | (mask >> 5)
            at = 4 * r_mask + h_mask
            joint[at] = mask
            table[at] = (q << 5) | s
    return CarrySupport(
        bytes(table),
        low.work + high.work + setup,
        low.evaluations + high.evaluations,
        max(low.max_separator, high.max_separator),
        tuple(joint),
    )

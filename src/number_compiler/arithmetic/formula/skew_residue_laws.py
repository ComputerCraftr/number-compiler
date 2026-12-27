"""Exact decimal skew coordinates; derived views are never carrier identity.

The 19 reachable (domain, mod9) pairs encode 0..18 exactly. This is not a
nine-state temporal quotient. The normalization law is total on the 27 input
pairs, with nonzero EQ residues excluded by the action admission predicate.
"""

from number_compiler.arithmetic.carry.carry_monoid import CarryFn, apply_carry_fn


def pair_no_growth(
    pair: int,
    left_in: int,
    left_out: int,
    right_in: int,
    right_out: int,
    base: int,
) -> int:
    """Pair publisher with both carry ports, at unchanged reflected extent."""
    return 2 * pair + left_in + right_in - base * (left_out + right_out)


def pair_growth_interior(
    pair: int,
    previous: int,
    left_in: int,
    left_out: int,
    right_in: int,
    right_out: int,
    base: int,
) -> int:
    """Publish a growth interior using the ordered, shifted high-side port.

    If each outgoing carry is the quotient of its corresponding source sum
    and inlet by ``base``, the result is the sum of the low normalized
    digit from ``pair`` and the high normalized digit from ``previous``.
    The caller supplies the source-bound carries; this operation does not
    infer or authenticate them.
    """
    return pair + previous + left_in + right_in - base * (left_out + right_out)


def pair_growth_edge(pair: int, first_out: int, base: int) -> int:
    """Pair the low normalized digit with the new most-significant one.

    The low external inlet is zero, and ``first_out`` is its outgoing carry.
    """
    return pair + 1 - base * first_out


def skew_pair_value(domain: int, residue: int) -> int:
    """Decode only at an explicitly requested observation boundary."""
    if type(domain) is not int or domain not in (0, 1, 2):
        raise ValueError("invalid skew domain")
    if type(residue) is not int or not 0 <= residue < 9:
        raise ValueError("invalid mod9 residue")
    if domain == 1:
        if residue:
            raise ValueError("EQ requires zero mod9 residue")
        return 9
    return residue if domain == 0 else (residue + 9 if residue else 18)


def skew_normalized_digit(domain: int, residue: int, incoming: int) -> int:
    """Local consumer law D=u+9z-rho, with no retained q/reset coordinate."""
    outgoing = apply_carry_fn(tuple(CarryFn)[domain], incoming)
    zero_lift = int(residue == 0 and (domain == 2 or domain == 1 and incoming == 0))
    return residue + 9 * zero_lift - outgoing + incoming

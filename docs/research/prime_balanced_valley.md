# Bounded balanced-valley prime source

`PrimePrefixRank.balanced_valley(histogram, lower, upper, center)` is an
explicit source-owned API for a physical valley histogram. `histogram` is a
15-tuple of counts for nonzero hexadecimal digits 1 through F, and `center`
is a certified lower bound on the separating zero run. In multiplication
order each row consists of descending ceil-half digit runs, the zero run,
and ascending floor-half digit runs. The exact output zero count is not
provided. This valley is a separate input contract from the ordinary
`prime --nth` or `arithmetic.hex-carry` recurrence.

For `5 <= lower <= upper <= 2*lower`, the band constructs a real binomial
support integer containing the primes in `(lower, upper]`. It requires each
nonzero input count to be at least twice the hexadecimal width of `upper`
and the zero lower bound to be at least that width. An empty interval needs
neither guard. The support construction and label selection are charged to
the existing rank owner, including retained payload and scratch allowance;
they may refuse the configured work or state budget. The integer support is
materialized, and no sublinear cold-acquisition bound is claimed.

```python
from contextlib import closing
from number_compiler.sequences.prime.select import PrimePrefixRank

with closing(PrimePrefixRank(max_states=100000, max_work=1000000, max_stages=4096)) as rank:
    with rank.balanced_valley(tuple(range(40, 55)), 1024, 2048, 8) as band:
        nonzero_counts = band.endpoint()
        first, last = band.first_label(), band.last_label()
        zero_lower_bound = band.center_lower_bound()
```

A guard or source-binding failure raises rather than manufacturing a result;
the caller can choose an exact physical fallback. The API neither issues a
chronological product nor authenticates an inlet obtained from another
recurrence. A band must be closed before its owning rank workspace.

The same band accepts `"inert"` and `"split"` as optional arguments to
`endpoint`, `first_label` and `last_label`. These select, respectively,
primes congruent to 3 and 1 modulo 4. The two branch supports are derived
once from the already issued all-prime support using a charged progression
product and GCD. The interval bound makes every selected prime its only
multiple in the interval. These are local residue selectors; they do not
establish a global theta-lift or ordered chronological matrix action.

# What the fractional certificates cover

For 1/7, following the repeating tail one place farther right each pair
gives a 78-pair cycle. Staying at tenths gives 5 after one pair, where
the six-digit periodic bulk would give 7. Its 13-pair cycle therefore
cannot certify the fixed tenths readout.

Run `sh check.sh /path/to/2rev10-fractional-stencil-and-rational-period.zip` here. It regenerates the two SAT instances and LRAT
proofs, checks them, checks the regenerated files against the retained
SHA-256 digests and replays the finite radix witnesses. The original fractional
kit has SHA-256 `3f71f6ffbc6a9f7fcba46c9c12e8633a8f80b3bbe76a5b7dd71ed9aef50fe0dc`.

[Production carry](../../../src/number_compiler/sequences/double_reverse/rational.py)
subtracts 10 times each outgoing carry at its own place and adds that
carry one place to the right. This yields the correction −99/10 times
the carry field before ordinary doubling. The [alignment tests](../../../tests/api/test_fractional_certificate_alignment.py)
exercise all 1,000 neighborhoods with nonterminating tails, the fixed
boundary through eight pairs and two moving cycles through the actual
evaluator. This is finite alignment evidence. The local LRAT result
does not verify arbitrary-depth Python execution.

The terminating seed 10^-662 instead uses the [integer orbit via the API](../../../src/number_compiler/api/number_api.py)
with the initial scale retained. Tenths reads integer depth 662.
The all-future claim depends on the separate `2rev10-cut662-lrat.zip`
with SHA-256 `61bc0ed28766c0ee5e8dd00fa5e4f0f23149d8e4f7c1994df9baa6abf7326965`.
Extract into an empty directory and run its own `sh check.sh`.
The separate guarded replay passed the generated hashes and all 13 LRAT
checks. Together with the finite witnesses this gives the 864-pair
tenths period from physical tick 16,446 on even samples.

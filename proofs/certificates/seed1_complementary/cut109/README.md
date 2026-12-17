# Seed 1, complementary cut 109

The seed-1 digit at this cut repeats every 576 physical ticks from tick
2224 onward on all four phases. Tick 2223 and its 576-tick successor differ.
The shifts 192 and 288 fail, so 576 is primitive. The same two split
checks hold for odd samples, giving a primitive 288-sample odd subsequence.
The rail reads the leading side at even ticks and the units side at odd
ticks, at one-based depth 109. The guard establishes digit readout,
not equality of full rows.

Run `sh check.sh /path/to/2rev10-cut109-complementary-lrat.zip` to regenerate the CNF and LRAT in a temporary directory,
verify their recorded hashes, and run the shared LRAT checker. It requires
Python 3.10 or newer, a C compiler, and `shasum`. The guard independently
replays digit arrays and integers from seed 1. The generator checks 21,500
local carry cases and constructs the finite-language induction obligations.
The LRAT checker verifies those obligations. The source-to-formula and
induction arguments remain trusted executable and mathematical bridges.
This receipt is an LRAT and executable certificate. It is not an Isabelle
kernel theorem or a proof for arbitrary seeds.

The supplied kit SHA-256 is
`32c7361e3d6b7656d824e459b24cdb841e1735ff3c5365146a38dcaef9af2423`.
The retained `receipt.txt` records the original run. The archived `index.json` mistakenly labels the
cut as 80. The verified generator uses `CUT = 109` for its obligations, and the replay
replaces only the stale index header with that constant. It checks the
regenerated label and requires unchanged CNF and LRAT hashes.
Neither the archive nor generated files are tracked.

The physical recurrence is the seed-1 double-reverse rule. The production
owner is the [double-reverse sequence implementation](../../../../src/number_compiler/sequences/double_reverse/).
The certificate is source-bound by its own literal replays, not by a formal
refinement of that production implementation.

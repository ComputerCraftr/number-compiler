# Seed 196: the annulus at cut 5,631 doubles, not triples

Run `sh check.sh /path/to/seed196-annular-doubling-at-cut5631.zip` with a C compiler and Python 3 with NumPy. The script writes an approximately 93 MiB scratch trace from literal seed-196 integer evolution (not included in the archive). The generated trace and executable guard cover all four phases of the alternating even-units / odd-leading rail, anchored at tick 180000. Cut 5631 is column 5630 in zero-based code.

Scope:
- The finite nine-state boundary closure quantifies all possible third digits for each reached border, establishing the repeating births 1,0,0,1 and no edge trimming. The isolated two-pair five-digit stencil follows by composing the width-aware one-tick rule implemented in replay.c.
- The executable guard verifies a forced 576-block phase word at all four phases through cut 5640, composing exact fixed-prefix evolution with overlapping triples, allowing the right exterior to be arbitrary. This is not a new LRAT suite.
- At cut 5631, 192 and 288 (the maximal proper divisors of 576) both fail. So the four-phase exported trace has primitive 576 blocks (2,304 ticks at aligned phases). The phase-zero digit alone also breaks both (see check below).
- The finite local response check compares digits at columns [5629,5633), threshold bits at the two seams of that band, and the band residue modulo 9 and 11. Both 288 and 864 break; 576 returns. The other physical rail is not included in this eventual-period claim.
- The untransported whole-source mod-11 residue does not close at these shifts. The replay independently checks the mod-11 phase transport multiplier 6^shift at all tested phases, and verifies that the whole-source mod-9 residue already matches. Do not mix the raw CRT coordinate into the annulus period.

The global CRT transport also follows algebraically: reversing an n-digit word multiplies its value modulo 11 by (-1)^(n-1). For a four-tick cycle of births 1,0,0,1, the sum of the four (width-1) values is odd at every starting phase, so four updates multiply by -16=6 mod 11. Mod 9 reversal has no sign and four updates multiply by 16=7. Thus the transported CRT projection, rather than raw residue equality, is appropriate for this rail comparison.

The supplied archive SHA-256 is `a97314a8c80d844ed334d1181d61f535419ff1be54cef6099b311a7ad805871e`. The check builds in a temporary directory and compares all output to the retained receipt. This is executable evidence, not an Isabelle or LRAT certificate.
